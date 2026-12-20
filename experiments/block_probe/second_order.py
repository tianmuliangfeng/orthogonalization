"""Verify finite contrasts by second directional derivatives and an extended calibration grid."""
import os
import sys
import json
import time
import math
import re
import hashlib
import tempfile
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F

STEPS = (.005, .01)
REPS = 16
RATIO = .5
BATCH = 4
N = 768
SEED = 47107
LAYERS = (11, 5)
MODEL_SHA = "248dfc3911869ec493c76e65bf2fcf7f615828b0254c12b473182f0f81d3a707"
MODEL = "https://huggingface.co/openai-community/gpt2/resolve/main/"
DATA = "https://huggingface.co/datasets/Salesforce/wikitext/resolve/main/wikitext-2-raw-v1/"
START = time.monotonic()


def progress(*msg):
    print(f"{time.monotonic()-START:.1f}s", *msg, flush=True)


def download(url, folder, expected=None):
    import requests
    target = folder / url.rsplit("/", 1)[1]
    for attempt in range(3):
        try:
            digest = hashlib.sha256()
            with requests.get(url + ("?download=true" if attempt == 1 else ""),
                              timeout=(15, 90), stream=True) as stream:
                if stream.status_code != 200:
                    raise ValueError(f"HTTP {stream.status_code}")
                with target.open("wb") as f:
                    for chunk in stream.iter_content(4 * 1024 * 1024):
                        digest.update(chunk)
                        f.write(chunk)
            if expected and digest.hexdigest() != expected:
                raise ValueError("Digest mismatch")
            progress(target.name, target.stat().st_size, digest.hexdigest())
            return target, digest.hexdigest()
        except Exception as exc:
            progress("download", attempt, target.name, type(exc).__name__,
                     str(exc)[:40] if isinstance(exc, ValueError) else "")
            time.sleep(3)
    raise RuntimeError("Could not retrieve " + target.name)


def setup(folder, info):
    from safetensors.torch import load_file
    from tokenizers import Tokenizer
    import pyarrow.parquet as pq
    info["files"] = {}
    path, info["files"]["tokenizer"] = download(MODEL + "tokenizer.json", folder)
    enc = Tokenizer.from_file(str(path))
    enc.no_truncation()
    enc.no_padding()
    seen = set()

    def windows(split, count):
        path, info["files"][split] = download(DATA + split + "-00000-of-00001.parquet", folder)
        rows = pq.read_table(path, columns=["text"])["text"].to_pylist()
        articles = []
        for text in rows:
            s = text.strip()
            if re.fullmatch(r"= [^=].*? =", s):
                articles.append([s])
            elif articles and s:
                articles[-1].append(s)
        ids, tokens = [], []
        for doc in articles:
            title = " ".join(doc[0].strip("= ").lower().split())
            if title in seen:
                continue
            seq = enc.encode("\n".join(doc[1:])).ids
            if len(seq) < 129:
                continue
            seen.add(title)
            seq = seq[:129]
            ids.append(hashlib.sha256(np.asarray(seq, dtype="<i4").tobytes()).hexdigest())
            tokens.append(seq)
            if len(tokens) == count:
                break
        if len(tokens) != count:
            raise ValueError((split, len(articles), len(tokens)))
        return ids, torch.tensor(tokens, device="cuda", dtype=torch.long)

    ab_ids, ab = windows("validation", 32)
    c_ids, c = windows("test", 32)
    assert len(set(ab_ids + c_ids)) == 64
    info["ids"] = {"A": ab_ids[:16], "B": ab_ids[16:], "C": c_ids}
    path, info["files"]["weights"] = download(MODEL + "model.safetensors", folder, MODEL_SHA)
    weights = {k.removeprefix("transformer."): v.contiguous() for k, v in
               load_file(str(path), device="cuda:0").items() if v.ndim <= 2}
    assert weights["h.11.attn.c_attn.weight"].shape == (768, 2304)
    return weights, {"A": ab[:16], "B": ab[16:], "C": c}


def norm(x, w, name):
    return F.layer_norm(x, (N,), w[name + ".weight"], w[name + ".bias"], 1e-5)


def block(x, w, layer, override=None):
    p = f"h.{layer}."
    h = norm(x, w, p + "ln_1")
    b, t, _ = h.shape
    mat = w[p+"attn.c_attn.weight"] if override is None or isinstance(override, tuple) else override
    qkv = torch.addmm(w[p+"attn.c_attn.bias"], h.flatten(0, 1), mat)
    if isinstance(override, tuple):
        col, direction, amplitude = override
        parts = list(qkv.chunk(3, -1))
        shift = (h @ direction.T) * amplitude[:, None, None]
        parts[col] = parts[col] + shift.flatten(0, 1)
        qkv = torch.cat(parts, -1)
    q, k, v = [z.reshape(b, t, 12, 64).transpose(1, 2) for z in qkv.chunk(3, -1)]
    a = F.scaled_dot_product_attention(q, k, v, is_causal=True)
    a = a.transpose(1, 2).reshape(b, t, N)
    x = x + (a @ w[p+"attn.c_proj.weight"] + w[p+"attn.c_proj.bias"])
    h = norm(x, w, p+"ln_2")
    h = F.gelu(h @ w[p+"mlp.c_fc.weight"] + w[p+"mlp.c_fc.bias"], approximate="tanh")
    return x + (h @ w[p+"mlp.c_proj.weight"] + w[p+"mlp.c_proj.bias"])


def prefix(w, tokens, layer):
    data = []
    for z in tokens.split(BATCH):
        x = w["wte.weight"][z[:, :-1]] + w["wpe.weight"][:z.shape[1]-1]
        for i in range(layer):
            x = block(x, w, i)
        data.append((x, z[:, 1:].contiguous()))
    return data


def losses(w, batch, layer, mat):
    x, y = batch
    x = block(x, w, layer, mat)
    for i in range(layer + 1, 12):
        x = block(x, w, i)
    x = norm(x, w, "ln_f")
    logits = F.linear(x.flatten(0, 1), w["wte.weight"])
    return F.cross_entropy(logits, y.flatten(), reduction="none").reshape(y.shape).double().mean(1)


def factors(grad):
    # One SVD per matrix in mathematical (output, input) order.
    u, s, vt = torch.linalg.svd(grad.detach().cpu().double(), full_matrices=False)
    u, s, vt = [z.cuda() for z in (u, s, vt)]
    two = s.view(2, -1).mean(1).repeat_interleave(N//2)
    return u, s, {"polar": u @ vt, "two": (u * two) @ vt, "raw": grad.double()}


def pairs(u, seed):
    # Independent signs and uniform permutations of the input columns.
    # The second direction swaps output subspaces, keeping every displacement length fixed.
    rng = np.random.default_rng(seed)
    scale = torch.ones(N, dtype=u.dtype, device=u.device)
    scale[N//2:] = RATIO
    left = u * scale
    right = torch.roll(u, N//2, 1) * scale
    for _ in range(REPS):
        order = torch.as_tensor(rng.permutation(N), device=u.device)
        signs = torch.as_tensor(rng.choice([-1., 1.], size=N), dtype=u.dtype, device=u.device)
        yield left[:, order] * signs, right[:, order] * signs


def commit(info):
    dest = Path("derivatives.json")
    tmp = Path("derivatives.tmp")
    tmp.write_text(json.dumps(info, allow_nan=False), encoding="utf-8")
    os.replace(tmp, dest)


def hvp(w, cache, layer, col, d):
    # Each article has its own scalar amplitude. The frozen network does
    # not mix articles. Gradients of summed losses are thus per-article.
    result = []
    for batch in cache:
        z = torch.zeros(len(batch[1]), device="cuda", dtype=torch.float32, requires_grad=True)
        loss = losses(w, batch, layer, (col, d.float(), z))
        g, = torch.autograd.grad(loss.sum(), z, create_graph=True)
        q, = torch.autograd.grad(g.sum(), z)
        assert torch.isfinite(q).all()
        result.extend(q.detach().double().tolist())
    return result


def measure(w, data, info, layer):
    cache = {k: prefix(w, z, layer) for k, z in data.items()}
    base = w[f"h.{layer}.attn.c_attn.weight"].clone().requires_grad_(True)
    for batch in cache["A"]:
        (losses(w, batch, layer, base).sum() / len(data["A"])).backward()
    grad = base.grad.detach()
    base = base.detach()
    x = torch.cat([norm(b[0], w, f"h.{layer}.ln_1").flatten(0, 1) for b in cache["A"]]).double()

    @torch.no_grad()
    def evaluate(m, which):
        return torch.cat([losses(w, b, layer, m) for b in cache[which]]).cpu().numpy()

    zero = {key: evaluate(base, key) for key in ("B", "C")}
    progress("base", layer, zero["C"].mean())
    if not (1.0 < zero["C"].mean() < 8.0):
        raise ValueError("Check model loading and evaluation")
    for k, kind in enumerate(("key", "value"), 1):
        sl = slice(k*N, (k+1)*N)
        u, s, ds = factors(grad[:, sl].T)
        seed = SEED + 100*layer + k
        row = dict(layer=layer, kind=kind, seed=seed, B=zero["B"].tolist(), C=zero["C"].tolist(),
                   masses=s.view(2, -1).sum(1).tolist(), gains={}, polar={}, pairs=[])

        def score(d, t, which):
            m = base.clone()
            m[:, sl].add_(d.T.float(), alpha=-t)
            return evaluate(m, which)

        for name, d in ds.items():
            size = (x @ d.T).norm() / x.norm()
            d = d / size
            grid = [0.] + [.00015625*2**j for j in range(14)]
            vals = [zero["B"].mean()] + [score(d, t, "B").mean() for t in grid[1:]]
            t = grid[int(np.argmin(vals))]
            row["gains"][name] = dict(scale=float(size), grid=grid, calibration=vals, t=t,
                                      loss=(score(d, t, "C") if t else zero["C"]).tolist())
        polar = ds["polar"]
        rnd = np.random.default_rng(seed+10000)
        rot = polar[rnd.permutation(N)] * torch.as_tensor(rnd.choice([-1., 1.], N), device="cuda")[:, None]
        row["polar"] = [hvp(w, cache["C"], layer, k, d) for d in (polar, rot)]
        for i, (d1, d2) in enumerate(pairs(u, seed)):
            a, b = d1.float().double(), d2.float().double()
            err = float((a.T @ a - b.T @ b).norm() / (a.T @ a).norm())
            if err > 1e-6:
                raise ValueError("Gram mismatch")
            row["pairs"].append(dict(gram=err, q=[hvp(w, cache["C"], layer, k, d) for d in (d1,d2)]))
            if i % 4 == 3:
                progress(layer, kind, i+1)
        assert np.array_equal(evaluate(base, "C"), zero["C"])
        info["rows"].append(row)
        commit(info)


def main():
    assert torch.cuda.is_available()
    torch.manual_seed(SEED)
    torch.set_num_threads(2)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cuda.enable_flash_sdp(False)
    torch.backends.cuda.enable_mem_efficient_sdp(False)
    if hasattr(torch.backends.cuda, "enable_cudnn_sdp"):
        torch.backends.cuda.enable_cudnn_sdp(False)
    info = dict(seed=SEED, model="openai-community/gpt2", dataset="Salesforce/wikitext-2-raw-v1",
                torch=str(torch.__version__), cuda=torch.version.cuda, gpu=torch.cuda.get_device_name(0),
                numpy=np.__version__, ratio=RATIO, reps=REPS, derivative_order=2, rows=[], complete=False)
    progress(info)
    with tempfile.TemporaryDirectory() as d:
        w, data = setup(Path(d), info)
        for layer in LAYERS:
            measure(w, data, info, layer)
    info["complete"] = True
    commit(info)
    progress("complete")


if __name__ == "__main__":
    main()
