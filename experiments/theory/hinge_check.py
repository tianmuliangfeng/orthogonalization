"""Reproduce the two-block hinge table in the manuscript.

Run ``python hinge_check.py`` with Python 3 and NumPy installed. The script
prints the results to standard output. All integrals use deterministic
Gauss--Legendre quadrature, repeated with two different numbers of nodes.

The gradient has normalized nuclear norm one. Each block has dimension n/2
and the larger block singular value accounts for 2/3 of the total mass.
"""

from math import expm1, lgamma, log, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


SIGNAL_MASS = 2.0 / 3.0
DIMENSIONS = (512, 2048, 8192)


def solve_increasing_root(function, left, right):
    if function(left) > 0 or function(right) < 0:
        raise ValueError(f"The interval [{left}, {right}] does not bracket a root")
    for _ in range(56):
        middle = (left + right) / 2
        if function(middle) < 0:
            left = middle
        else:
            right = middle
    return (left + right) / 2


def solve_hinge(dimension, log_cap, quadrature):
    """Return optimal singular-value ratio and gain for the two blocks."""
    nodes, weights = quadrature
    alpha = dimension / 4.0
    log_beta = 2 * lgamma(alpha) - lgamma(2 * alpha)
    signal_ratio = SIGNAL_MASS / (1.0 - SIGNAL_MASS)

    def moments(threshold, ratio):
        # U ~ Beta(n/4, n/4). Integrate on [threshold, 1] so that the
        # discontinuity of the indicator never lies inside a quadrature panel.
        if threshold == 1.0:
            return 0.0, 0.0, 0.0, 0.0
        half_width = (1.0 - threshold) / 2
        u = threshold + half_width * (1 + nodes)
        log_density = (alpha - 1) * (np.log(u) + np.log1p(-u)) - log_beta
        tilted_weights = half_width * weights * np.exp(log_cap + log_density)
        h = np.sqrt(1 + (ratio**2 - 1) * u)
        return (tilted_weights @ h, tilted_weights.sum(),
                tilted_weights @ (u / h), tilted_weights @ ((1 - u) / h))

    def direction_equation(ratio):
        # For x/y=ratio, set y so the positive hinge starts at threshold t.
        # Stationarity in scale requires B E[h(U) 1(U>t)] = s*ratio + 1-s.
        linear_gain = SIGNAL_MASS * ratio + 1.0 - SIGNAL_MASS
        threshold = solve_increasing_root(
            lambda t: linear_gain - moments(t, ratio)[0], 0.0, 1.0
        )
        _, gain, first, second = moments(threshold, ratio)
        # The block derivatives require ratio * first / second = s/(1-s).
        # Scale stationarity gives the gain B*P(U>t).
        return ratio * first / second - signal_ratio, gain

    if direction_equation(1.0)[0] >= 0.0:
        return 1.0, 1.0
    ratio = solve_increasing_root(
        lambda r: direction_equation(r)[0], 1.0, signal_ratio
    )
    return ratio, direction_equation(ratio)[1]


def predicted_limit(exponent):
    # For equal block dimensions, 4*t*(1-t)=exp(-4*b) on the upper branch.
    upper = (1 + sqrt(-expm1(-4 * exponent))) / 2
    t = min(upper, SIGNAL_MASS)
    ratio = SIGNAL_MASS * (1 - t) / (t * (1 - SIGNAL_MASS))
    gain = sqrt(SIGNAL_MASS**2 / t + (1 - SIGNAL_MASS)**2 / (1 - t))
    return ratio, gain


def main():
    quadratures = [leggauss(order) for order in (128, 192)]
    largest_difference = 0.0
    print('B             n         x/y          gain')
    for label, exponent in [('n', 0.0), ('exp(.01 n)', 0.01)]:
        for dimension in DIMENSIONS:
            log_cap = log(dimension) if exponent == 0.0 else exponent * dimension
            first, second = [solve_hinge(dimension, log_cap, quadrature)
                             for quadrature in quadratures]
            discrepancy = max(abs(a - b) for a, b in zip(first, second))
            largest_difference = max(largest_difference, discrepancy)
            if discrepancy > 1e-10:
                raise ArithmeticError(f'Quadrature disagreement at n={dimension}')
            print(f'{label:11} {dimension:5}   {second[0]:.8f}   {second[1]:.8f}')
        ratio, gain = predicted_limit(exponent)
        print(f'{label:11} limit   {ratio:.8f}   {gain:.8f}')
    print(f'Largest absolute difference, 128 vs 192 nodes: {largest_difference:.3g}')


if __name__ == '__main__':
    main()
