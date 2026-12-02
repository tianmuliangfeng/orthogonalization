"""Stage-local optimizer setup, online EMA, factor refresh and timing."""
import contextlib
from pathlib import Path
import sys
from time import perf_counter
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
for stage in ("05_bounded_strength", "10_refresh_diagnosis"):
    sys.path.insert(0, str(HERE.parent / stage))
from bounded import cap_factors
import core
import reference
import torch
from normalization_replay import ns5_normalize_before_cast


def ns5(gradient, steps=5):
    if steps != 5 or gradient.dtype != torch.float32:
        raise ValueError("the online protocol requires FP32 inputs and five NS iterations")
    return ns5_normalize_before_cast(gradient)


@contextlib.contextmanager
def matched_kernels():
    with patch.object(core, "ns5_eager", ns5), patch.object(reference, "zeropower_via_newtonschulz5", ns5):
        yield


class OnlineUpdate:
    def __init__(self, engine, cfg):
        self.engine = engine
        self.cfg = cfg
        self.obs = dict(engine.model.matrix_named_parameters())
        self.opt = core.install(engine, cfg["targets"])
        self.version = 0
        self.events = []
        self.times = {}
        self.opt.register_step_pre_hook(self.observe)

    @torch.no_grad()
    def observe(self, opt, args, kwargs):
        self.engine.sync()
        begin = perf_counter()
        for name in self.cfg["targets"]:
            grad = self.obs[name].grad
            if grad is None:
                raise RuntimeError(f"missing gradient for {name}")
            if name not in opt.raw_ema:
                opt.raw_ema[name] = torch.zeros_like(grad)
            opt.raw_ema[name].lerp_(grad, 1.0 - self.cfg["beta"])
        self.engine.sync()
        self.times["raw_ema"] = perf_counter() - begin

    def refresh(self):
        e = self.engine
        if e.step not in self.cfg["build_after"]:
            return 0.
        e.sync()
        begin = perf_counter()
        moments = core.cpu_tree(self.opt.raw_ema)
        transfer_end = perf_counter()
        raw = {name: core.covariance_factor(moments[name], self.cfg["rank"])[0] for name in self.cfg["targets"]}
        factors, metadata = cap_factors(raw, self.cfg["kappa_max"], self.cfg["rho_max"])
        solve_end = perf_counter()
        self.opt.factors = core.to_device(factors, e.device)
        self.opt.mode, self.opt.rho = "corrected", 1.0
        self.version = e.step
        e.sync()
        end = perf_counter()
        self.events.append(dict(built_after=e.step, effective=e.step+1, caps=metadata,
                                d2h=transfer_end-begin, svd_and_cap=solve_end-transfer_end, h2d=end-solve_end))
        return end - begin

    def snapshot(self):
        return dict(version=self.version, ema=core.cpu_tree(self.opt.raw_ema),
                    factors=core.cpu_tree(self.opt.factors), events=self.events)

    def restore(self, saved):
        expected = max([0] + [s for s in self.cfg["build_after"] if s <= self.engine.step])
        if saved["version"] != expected:
            raise ValueError("wrong checkpoint factor version")
        self.version, self.events = expected, saved["events"]
        self.opt.raw_ema = {n:v.to(self.engine.device) for n,v in saved["ema"].items()}
        self.opt.factors = core.to_device(saved["factors"], self.engine.device)
        self.opt.mode = "corrected" if expected else "nm"
        self.opt.rho = 1. if expected else 0.

