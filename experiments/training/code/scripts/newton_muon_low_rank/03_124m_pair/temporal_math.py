"""NS5 reference copied from temporal_refresh/03_mf00_mf02/temporal_math.py."""
import torch


def ns5_eager(gradient, steps=5):
    x = gradient.bfloat16() / gradient.norm().clamp_min(1e-7)
    transposed = gradient.shape[0] > gradient.shape[1]
    if transposed:
        x = x.T
    x = x.contiguous()
    for _ in range(steps):
        a = x @ x.T
        b = -4.7750 * a + 2.0315 * (a @ a)
        x = 3.4445 * x + b @ x
    return (x.T if transposed else x).to(gradient.dtype)
