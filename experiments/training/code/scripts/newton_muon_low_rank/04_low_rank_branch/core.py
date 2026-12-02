"""Frozen left covariance proxy on the historical preconditioned Nesterov input."""
import os
os.environ.setdefault('CUBLAS_WORKSPACE_CONFIG', ':4096:8')
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '03_124m_pair'))
import math
import torch
from engine import Engine, RestorableNewtonMuon, parameter_digest, cpu_tree
from temporal_math import ns5_eager


def covariance_factor(moment, rank):
    # Compact double-precision CPU SVD; include null-space eigenvalues for tall matrices.
    u, s, _ = torch.linalg.svd(moment.detach().double().cpu(), full_matrices=False)
    eig = torch.zeros(moment.shape[0], dtype=torch.float64)
    eig[:len(s)] = s.square()
    scale = max(float(eig.mean()), 1e-20)
    background = max(float(eig[rank:].mean()), scale*1e-8)
    factor = {'u': u[:, :rank].float(), 'excess': ((eig[:rank]-background).clamp_min(0)/scale).float(),
              'background': background/scale}
    spectrum = {'energy_rank': float(eig[:rank].sum()/eig.sum().clamp_min(1e-20)),
                'energy_rank32': float(eig[:32].sum()/eig.sum().clamp_min(1e-20)),
                'background': factor['background'], 'eigenvalues': eig.tolist()}
    return factor, spectrum


def random_factor(factor, seed):
    g = torch.Generator(device='cpu').manual_seed(seed)
    q, _ = torch.linalg.qr(torch.randn(factor['u'].shape, dtype=torch.float64, generator=g), mode='reduced')
    return {**factor, 'u': q.float()}


def to_device(factors, device):
    return {name: {key: value.to(device) if isinstance(value, torch.Tensor) else value
                   for key, value in f.items()} for name, f in factors.items()}


def sqrt_action(x, factor, rho):
    u, excess, background = factor['u'], factor['excess'], factor['background']
    base = math.sqrt(background)
    coefficient = (background+rho*excess).sqrt()-base
    return base*x + u @ (coefficient[:, None]*(u.T @ x))


def corrected_direction(x, baseline, factor, rho):
    if rho == 0:
        return baseline
    q = sqrt_action(ns5_eager(sqrt_action(x, factor, rho)), factor, rho)
    norm = q.norm()
    if not bool(torch.isfinite(q).all()) or float(norm) <= 0:
        raise FloatingPointError('invalid low-rank direction')
    return q * (baseline.norm()/norm)


class FrozenNewtonMuon(RestorableNewtonMuon):
    def configure(self, names, targets, mode='nm', factors=None, rho=0., observe_beta=None, capture=False):
        self.names = {id(p): name for name, p in names}
        self.targets = set(targets)
        assert self.targets <= set(self.names.values())
        self.mode, self.factors, self.rho = mode, factors or {}, rho
        self.observe_beta, self.capture = observe_beta, capture
        self.raw_ema, self.captured = {}, {}
        self.correction_seconds = 0.

    @torch.no_grad()
    def step(self, closure=None):
        if closure is not None:
            raise ValueError('closure unsupported in this frozen experiment')
        raw = {}
        for group in self.param_groups:
            for p in group['params']:
                name = self.names[id(p)]
                if name not in self.targets or p.grad is None:
                    continue
                if self.observe_beta is not None:
                    if name not in self.raw_ema:
                        self.raw_ema[name] = torch.zeros_like(p.grad)
                    self.raw_ema[name].lerp_(p.grad, 1.-self.observe_beta)
                if self.capture:
                    raw[name] = p.grad.clone()
        self._pre_step()
        for group in self.param_groups:
            lr, beta, steps = float(group['lr']), float(group['momentum']), int(group['ns_steps'])
            if steps != 5:
                raise ValueError('this experiment pins NS5')
            for p in group['params']:
                if p.grad is None:
                    continue
                name = self.names[id(p)]
                gradient, state = p.grad, self.state[p]
                momentum = state.get('momentum')
                if momentum is None:
                    momentum = state['momentum'] = torch.zeros_like(p, dtype=torch.float32)
                momentum.lerp_(gradient, 1.-beta)
                x = torch.lerp(gradient, momentum, beta)
                baseline = ns5_eager(x, steps=steps)
                scale = math.sqrt(max(1., float(p.shape[0])/float(p.shape[1])))
                if self.capture and name in self.targets:
                    self.captured[name] = {'x': x.clone(), 'baseline': baseline.clone(), 'raw': raw[name], 'lr_scale': lr*scale}
                q = baseline
                if self.mode != 'nm' and name in self.targets:
                    q = corrected_direction(x, baseline, self.factors[name], self.rho)
                p.add_(q, alpha=-lr*scale)


def install(engine, targets, mode='nm', factors=None, rho=0., observe_beta=None, capture=False):
    old = engine.opt.state_dict()
    named = engine.model.matrix_named_parameters()
    opt = FrozenNewtonMuon([p for _, p in named], engine.model.preconditioner_groups(), **engine.c['newton'])
    opt.load_state_dict(old)
    opt.configure(named, targets, mode, factors, rho, observe_beta, capture)
    engine.opt = opt
    return opt


def subspace_angles(before, after):
    singular = torch.linalg.svdvals(before.double().T @ after.double()).clamp(0, 1)
    angles = torch.rad2deg(torch.acos(singular))
    return {'mean_degrees': float(angles.mean()), 'max_degrees': float(angles.max()), 'all_degrees': angles.tolist()}
