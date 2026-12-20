"""Exploratory last-block controls on short-schedule Muon checkpoints."""
import argparse
import hashlib
import json
import sys
import time
from pathlib import Path
from types import MethodType

import torch
from torch.nn.attention import SDPBackend, sdpa_kernel

HERE = Path(__file__).resolve().parent
SEEDS = (20261121, 20261122, 20261123)
ROTATIONS = (104729, 130363)
KEYS = {"k": "attn.k", "v": "attn.v", "up": "mlp.up", "gate": "mlp.gate"}
H, T, LIMIT = 0.0025, 0.01, 0.04


def norm64(self, x):
    return x * torch.rsqrt(x.square().mean(dim=-1, keepdim=True) + self.eps) * self.weight


def factors(g):
    u, s, vt = torch.linalg.svd(g, full_matrices=False)
    polar = u @ vt
    split = s.reshape(2, -1)
    two = split.mean(1, keepdim=True).expand_as(split).reshape(-1)
    return {"polar": polar, "two_block": (u * two) @ vt, "raw": g}


def signed_rows(d, seed, within):
    gen = torch.Generator().manual_seed(seed)
    n = d.shape[0]
    order = torch.randperm(n, generator=gen)
    signs = 2 * torch.randint(2, (n,), generator=gen) - 1
    if within:
        # Reuse the same signs. The new permutation respects the 12 head boundaries.
        assert n == 768
        order = torch.cat([64 * j + torch.randperm(64, generator=gen) for j in range(12)])
        assert torch.equal(order // 64, torch.arange(n) // 64)
    assert torch.equal(order.sort().values, torch.arange(n))
    out = signs[:, None] * d[order]
    err = float((out.T @ out - d.T @ d).norm() / (d.T @ d).norm())
    if err > 1e-12:
        raise ArithmeticError("Displacement Gram matrix changed")
    return out, err


def run(args):
    start = time.monotonic()
    sys.path.insert(0, str(args.training / "code/scripts/muon_curvature_threshold"))
    import probe
    from reference import RMSNorm

    panel = probe.read(args.panel)
    if panel["panel_id"] != "panel_2":
        raise ValueError("Use panel 2 from the long study")
    ids, tokens = probe.load_data(panel, probe.ModelConfig(), "cpu")
    docs = {k: v[:16] for k, v in ids.items()}
    tokens = {k: t[:16, :129].contiguous() for k, t in tokens.items()}
    if len(set(sum(docs.values(), []))) != 48:
        raise ValueError("Unexpected document overlap")
    digest = probe.sha(args.checkpoint)
    expected = probe.read(args.checkpoint.with_name("summary.json"))["checkpoint_sha256"]
    if expected != digest:
        raise ValueError("Checkpoint hash mismatch")
    ck = torch.load(args.checkpoint, weights_only=True, map_location="cpu", mmap=True)
    state = ck["engine"]
    if ck["method"] != "muon" or state["step"] != 192 or ck["seed"] not in SEEDS:
        raise ValueError("Use a short-schedule Muon checkpoint")
    with torch.device("meta"):
        model = probe.LlamaForCausalLM(probe.ModelConfig(), "muon")
    model.load_state_dict(state["model"], strict=True, assign=True)
    model.eval().requires_grad_(False)
    opt = state["matrix_optimizer"]
    group, = opt["param_groups"]
    # The registered optimizer iterates over all hidden-layer matrices in model order.
    names = [n for n in state["model"] if n.startswith("layers.") and state["model"][n].ndim == 2]
    assert names == [n for n, _ in model.matrix_named_parameters() if n.startswith("layers.")]
    index = dict(zip(names, group["params"], strict=True))
    assert group["momentum"] == 0.95 and len(index) == 84
    cache = {k: [(x.double(), y) for x, y in probe.prefix(model, t, 11, 2)] for k, t in tokens.items()}
    block = model.layers[11].double()
    model.lm_head.double()
    model.norm.double()
    model.rope_cos, model.rope_sin = model.rope_cos.double(), model.rope_sin.double()
    for module in [*block.modules(), model.norm]:
        if isinstance(module, RMSNorm):
            module.forward = MethodType(norm64, module)
    matrices = {k: f"layers.11.{v}_proj.weight" for k, v in KEYS.items()}
    params = {k: model.get_parameter(name) for k, name in matrices.items()}
    for p in params.values():
        p.requires_grad_(True)
    for x, y in cache["A"]:
        (probe.losses(model, x, 11, y).sum() / len(docs["A"])).backward()
    grad = {k: p.grad.detach() for k, p in params.items()}
    model.requires_grad_(False)
    activations = torch.cat([block.attn_norm(x).flatten(0, 1) for x, _ in cache["A"]])
    base = {k: probe.evaluate(model, cache[k], 11) for k in ("B", "C")}
    result = dict(seed=ck["seed"], step=192, checkpoint_sha256=digest, panel=probe.fingerprint(panel),
                  docs=docs, base=base, matrices={}, torch=str(torch.__version__), threads=torch.get_num_threads(),
                  amplitude=T, h=H, cap=LIMIT, rotation_seeds=ROTATIONS, context=128)
    print(ck["seed"], "prefix and gradient ready", round(time.monotonic()-start, 1), flush=True)
    for key, param in params.items():
        original = param.clone()
        row = {"rotations": {}, "gram_errors": []}
        result["matrices"][key] = row

        def measure(which, direction, t):
            if t == 0:
                return base[which]
            try:
                param.copy_(original - t * direction)
                return probe.evaluate(model, cache[which], 11)
            finally:
                param.copy_(original)

        alternatives = factors(grad[key])
        d = alternatives["polar"]
        row["rotations"]["identity"] = dict(minus=measure("C", d, T), plus=measure("C", d, -T))
        for i, seed in enumerate(ROTATIONS, 1):
            for mode in (("global", "within") if key in ("k", "v") else ("global",)):
                rotated, err = signed_rows(d, seed, mode == "within")
                row["gram_errors"].append(err)
                row["rotations"][mode + str(i)] = dict(minus=measure("C", rotated, T),
                                                       plus=measure("C", rotated, -T))
        if key in ("k", "v"):
            # Hypothetical next Nesterov input at the frozen state, before filtering.
            ema = opt["state"][index[matrices[key]]]["momentum"].double()
            g = grad[key]
            nesterov = torch.lerp(g, torch.lerp(ema, g, 0.05), 0.95)
            row["fits"] = {}
            for source, directions in [("gradient", alternatives), ("nesterov", factors(nesterov))]:
                fit = {}
                row["fits"][source] = fit
                for label, raw in directions.items():
                    scale = float(activations.norm() / (activations @ raw.T).norm())
                    direction = scale * raw
                    ratio = float((activations @ direction.T).norm() / activations.norm())
                    if abs(ratio - 1) > 1e-11:
                        raise ArithmeticError("RMS normalization failed")
                    b0 = base["B"]
                    bm = measure("B", direction, H)
                    bp = measure("B", direction, -H)
                    linear = (probe.fmean(bp) - probe.fmean(bm)) / (2 * H)
                    curvature = (probe.fmean(bp) + probe.fmean(bm) - 2 * probe.fmean(b0)) / H**2
                    possible = [0., LIMIT]
                    if curvature > 0 and 0 < linear / curvature < LIMIT:
                        possible.append(linear / curvature)
                    trial = max(possible, key=lambda u: linear * u - 0.5 * curvature * u**2)
                    validation = measure("B", direction, trial)
                    t = trial if probe.fmean(validation) < probe.fmean(b0) else 0.
                    fit[label] = dict(t=t, trial=trial, scale=scale, rms_ratio=ratio,
                                      minus=bm, plus=bp, validation=validation, loss=measure("C", direction, t))
        if not torch.equal(original, param):
            raise ArithmeticError("Failed to restore matrix")
        print(ck["seed"], key, "complete", round(time.monotonic()-start, 1), flush=True)
    restored = probe.evaluate(model, cache["C"], 11)
    if restored != base["C"]:
        raise ArithmeticError("Baseline changed")
    result["restored"] = True
    args.output.parent.mkdir(exist_ok=True, parents=True)
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(result, stream, allow_nan=False, indent=2)
        stream.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--training", type=Path, default=HERE.parent / "training")
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--panel", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    torch.set_num_threads(6)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    with sdpa_kernel(SDPBackend.MATH):
        run(args)
