"""Finite-width uniform-shell hinge gains for a two-level gradient.

Run with Python 3 and NumPy. The radius matches the first two moments of
chi_n/sqrt(n). Angular beta integrals are split at both radial boundaries.
Each row is checked against the block stationarity equations, two quadrature
orders, the exact polar optimum, and the fixed-sphere comparison theorem.
"""
from math import exp, lgamma, log, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss

from hinge_check import SIGNAL_MASS, solve_hinge, solve_increasing_root


def solve_shell(n, b, quadrature):
    cap = exp(n * b)
    mean = exp(lgamma((n + 1) / 2) - lgamma(n / 2) - log(n / 2) / 2)
    deviation = sqrt(3 * (1 - mean**2))
    low, high = mean - deviation, mean + deviation
    width = high - low
    shape = n / 4
    log_beta = 2 * lgamma(shape) - lgamma(2 * shape)
    nodes, weights = quadrature
    s = SIGNAL_MASS

    def moments(ratio, q):
        # Block scales are (ratio/q, 1/q). For each angular energy u,
        # radial integration is exact with threshold q/h(u).
        span = (ratio - 1) * (ratio + 1)
        breaks = [0.0, 1.0]
        if span:
            for radius in (low, high):
                split = (q - radius) * (q + radius) / (radius**2 * span)
                if 0 < split < 1:
                    breaks.append(split)
        breaks.sort()
        total = np.zeros(4)
        for left, right in zip(breaks[:-1], breaks[1:]):
            u = left + (right - left) * (1 + nodes) / 2
            complement = (1 - right) + (right - left) * (1 - nodes) / 2
            h = np.sqrt(1 + span * u)
            cutoff = q / h
            start = np.clip(cutoff, low, high)
            mass = (high - start) / width
            first = mass * (high + start) / 2
            hinge = mass * ((high - start) / 2 + np.maximum(start - cutoff, 0)) / cutoff
            log_density = (shape - 1) * (np.log(u) + np.log(complement)) - log_beta
            quadrature_weights = weights * (right - left) / 2 * np.exp(log_density)
            total += cap * np.array([quadrature_weights @ (ratio * u / h * first),
                                     quadrature_weights @ (complement / h * first),
                                     quadrature_weights @ mass, quadrature_weights @ hinge])
        return total

    def at_ratio(ratio):
        linear = s * ratio + 1 - s

        def scale_equation(q):
            first, second, _, _ = moments(ratio, q)
            return linear - ratio * first - second

        q = solve_increasing_root(scale_equation, low, ratio * high)
        first, second, tail_gain, penalty = moments(ratio, q)
        return first / second - s / (1 - s), linear / q - penalty, tail_gain, first, second

    ratio = solve_increasing_root(lambda r: at_ratio(r)[0], 1, 2)
    _, gain, tail_gain, first, second = at_ratio(ratio)
    # On the polar ray, q solves cap * E[R 1(R>q)] = 1.
    polar_cutoff = sqrt(high**2 - 2 * width / cap)
    polar_gain = 2 / (high + polar_cutoff)
    polar_check = at_ratio(1)[1]
    errors = [abs(gain - tail_gain), abs(first - s), abs(second - (1 - s)),
              abs(polar_gain - polar_check)]
    lower = solve_hinge(n, n * b + log(high), quadrature)[1] / high
    upper = solve_hinge(n, n * b + log(low), quadrature)[1] / low
    if not (lower - 1e-10 <= gain <= upper + 1e-10 and
            1 / high <= polar_gain <= 1 / low and gain + 1e-11 >= polar_gain):
        raise ArithmeticError("Finite-width shell comparison failed")
    return np.array([ratio, gain, polar_gain]), max(errors)


def main():
    orders = [leggauss(order) for order in (64, 112)]
    max_order_error = max_residual = 0.0
    print("n       b          x/y         optimum       polar         gap")
    for n in (64, 128, 256):
        for b in (.03, .06):
            (row1, err1), (row2, err2) = [solve_shell(n, b, rule) for rule in orders]
            max_order_error = max(max_order_error, np.max(np.abs(row1 - row2)))
            max_residual = max(max_residual, err1, err2)
            ratio, gain, polar = row2
            print(f"{n:3d}    {b:.2f}    {ratio:.9f}   {gain:.9f}   "
                  f"{polar:.9f}   {gain - polar:.9f}")
    print(f"Maximum discrepancy, 64 vs 112 nodes: {max_order_error:.3g}")
    print(f"Maximum stationarity, tail-gain or polar residual: {max_residual:.3g}")
    if max(max_order_error, max_residual) > 1e-7:
        raise ArithmeticError("Shell optimizer failed tolerance")


if __name__ == "__main__":
    main()
