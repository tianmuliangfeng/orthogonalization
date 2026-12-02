"""Two-block one-step hinge gains for g/sqrt(n) with g standard Gaussian.

Run with Python 3, NumPy and ReportLab. Prints finite-width results and writes
radial_figure.pdf in the working directory.
"""
from math import asinh, erfc, exp, expm1, lgamma, log, log1p, pi, sqrt
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from reportlab.lib.colors import HexColor

from hinge_check import solve_hinge


THETA = np.array([0.5, 0.5])
MASS = np.array([2 / 3, 1 / 3])
DIMENSIONS = (256, 512, 1024)
EXPONENTS = (0.01, 0.03, 0.06)


def positive_root(function):
    """Bisect a continuous increasing function with f(0) <= 0."""
    left, right = 0.0, 1.0
    while function(right) < 0:
        right *= 2
    for _ in range(60):
        middle = (left + right) / 2
        if function(middle) < 0:
            left = middle
        else:
            right = middle
    return (left + right) / 2


def gaussian_limit(b):
    """Return block-scale ratio, optimal gain and polar-ray gain."""
    def energy(t):
        return (THETA + np.sqrt(THETA**2 + 4 * t * MASS**2)) / 2

    def rate(t):
        w = energy(t)
        return (w - THETA - THETA * np.log(w / THETA)).sum() / 2

    t = positive_root(lambda t: rate(t) - b) if b else 0
    w = energy(t)
    gain = sqrt(np.sum(MASS**2 / w))
    scale = MASS / (gain * w)
    excess = positive_root(lambda z: (z - log1p(z)) / 2 - b) if b else 0
    return scale[0] / scale[1], gain, 1 / sqrt(1 + excess)


def sphere_limit(b):
    u = min(MASS[0], (1 + sqrt(-expm1(-4 * b))) / 2)
    ratio = MASS[0] * (1 - u) / (MASS[1] * u)
    gain = sqrt(MASS[0]**2 / u + MASS[1]**2 / (1 - u))
    return ratio, gain, 1.0


class GaussianBlockHinge:
    def __init__(self, n, b, order):
        self.n = n
        self.log_cap = n * b
        self.angular, weights = leggauss(order)
        self.angular = (1 + self.angular) / 2
        alpha = n / 4
        u = self.angular
        angular_log = ((alpha - 1) * (np.log(u) + np.log1p(-u))
                       + lgamma(2 * alpha) - 2 * lgamma(alpha))
        self.angular_weights = weights * np.exp(angular_log) / 2
        if abs(self.angular_weights.sum() - 1) > 3e-11:
            raise ArithmeticError("Insufficient angular quadrature order")
        self.block_energy = np.column_stack((u, 1 - u))
        self.radial_nodes, self.radial_weights = leggauss(order)
        self.radial_nodes = (1 + self.radial_nodes) / 2
        self.radial_weights /= 2
        k = n / 2
        self.log_radial_constant = log(2) + k * log(k) - lgamma(k)

    def radial_log_density(self, r):
        return (self.log_radial_constant + (self.n - 1) * np.log(r)
                - self.n * r**2 / 2)

    def scaled_radial_moments(self, cutoff):
        """B times upper radial tail mass and first moment, by direct quadrature."""
        # For n>=256, b<=.06 the scaled first moment beyond 3 is <1e-300
        # (gamma tail bound), well below all reported absolute tolerances.
        width = np.maximum(3.0 - cutoff, 0)
        r = cutoff[:, None] + width[:, None] * self.radial_nodes
        weighted = (width[:, None] * self.radial_weights
                    * np.exp(self.log_cap + self.radial_log_density(r)))
        return weighted.sum(axis=1), (weighted * r).sum(axis=1)

    def gamma_check(self, cutoff):
        """Independent upper tails from integer and half-integer gamma sums."""
        k = self.n // 2
        x = k * cutoff**2
        def terms(indices):
            offsets = np.array([lgamma(j + 1) for j in indices])
            return np.exp(self.log_cap - x[:, None]
                          + np.log(x)[:, None] * indices - offsets).sum(axis=1)
        tail = terms(np.arange(k))
        first = terms(np.arange(k) + 0.5)
        first += exp(self.log_cap) * np.array([erfc(sqrt(z)) for z in x])
        mean_r = exp(lgamma(k + 0.5) - lgamma(k) - log(k) / 2)
        return tail, mean_r * first

    def evaluate(self, scales, independent=False):
        # Radius = R h(U), R=chi_n/sqrt(n), U~Beta(n/4,n/4) independent.
        h = np.sqrt(self.block_energy @ scales**2)
        cutoff = 1 / h
        tail, first = (self.gamma_check(cutoff) if independent
                       else self.scaled_radial_moments(cutoff))
        weights = self.angular_weights
        dh = self.block_energy * scales / h[:, None]
        gradient = (weights * first) @ dh - MASS
        cost = weights @ (h * first - tail) - MASS @ scales

        # d(B E[R 1_{R>1/h}])/dh = B p_R(1/h)/h^3.
        boundary = np.exp(self.log_cap + self.radial_log_density(cutoff)) / h**3
        hessian = np.diag((weights * first / h) @ self.block_energy)
        hessian += dh.T @ ((weights * (boundary - first / h))[:, None] * dh)
        return cost, gradient, hessian, weights @ tail

    def optimum(self):
        # Along the polar ray, stationarity requires B E[R 1_{R>1/t}] = 1.
        def polar_equation(scale):
            if scale == 0:
                return -1.0
            cutoff = np.array([1 / scale])
            return self.scaled_radial_moments(cutoff)[1][0] - 1

        polar_scale = positive_root(polar_equation)
        polar = np.full(2, polar_scale)
        polar_cost = self.evaluate(polar)[0]
        scales = polar.copy()
        for _ in range(40):
            cost, gradient, hessian, _ = self.evaluate(scales)
            if np.linalg.norm(gradient, ord=np.inf) < 2e-12:
                return scales, -cost, polar, -polar_cost
            step = np.linalg.solve(hessian, gradient)
            fraction = 1.0
            for _ in range(45):
                proposed = scales - fraction * step
                if np.min(proposed) > 0:
                    new_cost, new_grad, _, _ = self.evaluate(proposed)
                    armijo = new_cost < cost - 1e-4 * fraction * (step @ gradient)
                    local = (np.linalg.norm(gradient) < 1e-5
                             and np.linalg.norm(new_grad) < np.linalg.norm(gradient))
                    if armijo or local:
                        scales = proposed
                        break
                fraction /= 2
            else:
                raise ArithmeticError("Newton line search failed")
        raise ArithmeticError("Newton solve did not converge")


def checked_result(n, b):
    main = GaussianBlockHinge(n, b, 112)
    scales, gain, polar, polar_gain = main.optimum()
    check = GaussianBlockHinge(n, b, 176)
    discrepancy = 0.0
    for trial, expected_gain, on_ray in [(scales, gain, False), (polar, polar_gain, True)]:
        cost, gradient, _, scaled_tail = check.evaluate(trial, independent=True)
        residual = abs(gradient.sum()) if on_ray else np.max(abs(gradient))
        # At either optimum, multiplying the scale equation by the scale
        # cancels the first radial moment, leaving gain = B P(radius > 1).
        discrepancy = max(discrepancy, residual, abs(cost + expected_gain),
                          abs(scaled_tail - expected_gain))
    if discrepancy > 5e-10:
        raise ArithmeticError(f"Independent check failed at n={n}, b={b}: {discrepancy}")
    return (scales[0] / scales[1], gain, polar_gain), discrepancy


def plot(results, destination, *, mark_transition=False):
    from figure_fonts import BOLD, REGULAR, figure_canvas

    pdf = figure_canvas(destination, (690, 243))
    ink, gray, teal, rust, grid = map(HexColor, (
        "#1C2B3A", "#475969", "#06686A", "#AA491D", "#DCE3E7"))
    pdf.setTitle("One-step spectral choice for fixed and Gaussian radii")

    def text_at(x, y, label, size=10.5, color=ink, bold=False):
        pdf.setFillColor(color)
        pdf.setFont(BOLD if bold else REGULAR, size)
        pdf.drawString(x, y, label)

    def marker(x, y, filled):
        pdf.setFillColor(teal if filled else HexColor("#FFFFFF"))
        pdf.setStrokeColor(teal)
        pdf.circle(x, y, 2.7, stroke=1, fill=1)

    bmax = 0.08
    bgrid = np.linspace(0, bmax, 241)
    data = [(gaussian_limit(b), sphere_limit(b)) for b in bgrid]
    xwidth, yheight, y0 = 267, 139, 55
    for column, x0, title, lo, hi, ticks in [
        (0, 46, "Optimal ratio of update singular values", 0.96, 2.02, (1, 1.25, 1.5, 1.75, 2)),
        (1, 391, "Gain over the best polar-ray update", -0.002, 0.056, (0, 0.01, 0.02, 0.03, 0.04, 0.05))]:
        def xy(b, value):
            return x0 + xwidth * b / bmax, y0 + yheight * (value - lo) / (hi - lo)
        def quantity(result):
            return result[0] if column == 0 else result[1] - result[2]
        text_at(x0, 214, title, 13, bold=True)
        for value in ticks:
            x, y = xy(0, value)
            pdf.setStrokeColor(grid)
            pdf.setLineWidth(0.5)
            pdf.line(x, y, x + xwidth, y)
            pdf.setFillColor(gray)
            pdf.setFont(REGULAR, 10.5)
            pdf.drawRightString(x - 5, y - 3.5, f"{value:g}")
        if mark_transition:
            transition = log(9 / 8) / 4
            xpos = xy(transition, lo)[0]
            pdf.saveState()
            pdf.setStrokeColor(gray)
            pdf.setLineWidth(0.8)
            pdf.setDash(3, 2)
            pdf.line(xpos, y0, xpos, y0 + yheight)
            pdf.restoreState()
            text_at(xpos + 3, y0 + yheight + 2, "b*")
        for series, color in [(0, teal), (1, rust)]:
            line = pdf.beginPath()
            for j, (b, pair) in enumerate(zip(bgrid, data)):
                x, y = xy(b, quantity(pair[series]))
                if j == 0:
                    line.moveTo(x, y)
                else:
                    line.lineTo(x, y)
            pdf.setStrokeColor(color)
            pdf.setLineWidth(1.8)
            pdf.drawPath(line)
        for n in (256, 1024):
            for b in EXPONENTS:
                marker(*xy(b, quantity(results[n, b])), n == 1024)
        pdf.setFillColor(gray)
        pdf.setFont(REGULAR, 10.5)
        for b in (0, 0.02, 0.04, 0.06, 0.08):
            pdf.drawCentredString(xy(b, 0)[0], y0 - 12, f"{b:g}")
        pdf.drawCentredString(x0 + xwidth / 2, y0 - 26, "Curvature exponent b")
    for x, color, name in [(46, teal, "Gaussian limit"), (181, rust, "Fixed-sphere limit")]:
        pdf.setStrokeColor(color)
        pdf.setLineWidth(1.8)
        pdf.line(x, 12, x + 18, 12)
        text_at(x + 24, 9, name)
    marker(379, 12, False)
    text_at(387, 9, "Gaussian n = 256")
    marker(532, 12, True)
    text_at(540, 9, "Gaussian n = 1024")
    pdf.save()


def linear_profile_check():
    """Check Gaussian continuum gains for normalized singular values a(t)=2t."""
    nodes, weights = leggauss(96)
    t_grid = (1 + nodes) / 2
    weights /= 2

    def primitives(alpha):
        # w(t)=(1+sqrt(1+c^2 t^2))/2; integrate log(w) by parts.
        c = 4 * sqrt(alpha)
        if c == 0:
            return 1.0, 0.0
        average_inverse_root = asinh(c) / c
        root = sqrt(1 + c*c)
        mean_w = 0.5 + (root + average_inverse_root) / 4
        mean_log_w = log((1 + root) / 2) - 1 + average_inverse_root
        return mean_w, mean_log_w

    def rate(alpha):
        mean_w, mean_log = primitives(alpha)
        return (mean_w - 1 - mean_log) / 2

    print("Gaussian linear continuum profile a(t)=2t")
    print("b       alpha        gain J=2     gain J=8     gain J=32    gain J=256   continuum")
    for b in (0.01, 0.1, 0.5):
        alpha = positive_root(lambda v: rate(v) - b)
        mean_w, mean_log = primitives(alpha)
        continuum = sqrt((mean_w - 1) / alpha)
        # Check the two primitives and gain integrand independently by quadrature.
        a_grid = 2 * t_grid
        w = (1 + np.sqrt(1 + 4 * alpha * a_grid**2)) / 2
        verification = (weights @ w - mean_w, weights @ np.log(w) - mean_log,
                        sqrt(weights @ (a_grid**2 / w)) - continuum)
        if max(map(abs, verification)) > 2e-13:
            raise ArithmeticError(f"Continuum integral disagreement at b={b}")
        gains = []
        for blocks in (2, 4, 8, 16, 32, 64, 128, 256):
            # Midpoint values are the exact dyadic averages of this linear profile.
            a = (2 * np.arange(blocks) + 1) / blocks

            def block_w(v):
                return (1 + np.sqrt(1 + 4 * v * a**2)) / 2

            def excess(v):
                energy = block_w(v)
                return np.mean(energy - 1 - np.log(energy)) / 2 - b

            v = positive_root(excess)
            gains.append(sqrt(np.mean(a**2 / block_w(v))))
        if min(np.diff(gains)) <= 0 or not 0 < continuum - gains[-1] < 3e-6:
            raise ArithmeticError(f"Dyadic refinement failed at b={b}")
        print(f"{b:<5.2f} {alpha:>10.7f}  {gains[0]:.9f}  {gains[2]:.9f}  "
              f"{gains[4]:.9f}  {gains[-1]:.9f}  {continuum:.9f}")


def large_budget_check():
    """Cross-check the KKT solution by minimization over angular energy."""
    divergence = float(THETA @ np.log(THETA/MASS))
    print("b        Gaussian V/P-1       D/(2h_b)         D/(4b)")
    relative_errors = []
    for b in (1, 10, 100):
        _, gain, polar = gaussian_limit(b)
        gap = gain/polar-1
        h_budget = polar**-2
        approximation = divergence/(2*h_budget)

        def angular_objective(u):
            # For a fixed two-block angular share, spend the remaining
            # budget on the upper radial root to maximize total energy.
            angular_rate = -log(4*u*(1-u))/4
            excess = positive_root(lambda z: (z-log1p(z))/2+angular_rate-b)
            return sqrt((MASS[0]**2/u + MASS[1]**2/(1-u))/(1+excess))

        # The upper radial root is maximal at theta; the angular objective
        # is minimal at s. No direction outside [theta,s] can improve both.
        lo, hi = THETA[0], MASS[0]
        # The dual objective has convex sublevel sets in z. Along angular
        # coordinates a sublevel set is still an interval (normalize z by sum).
        for _ in range(72):
            x1, x2 = (2*lo+hi)/3, (lo+2*hi)/3
            if angular_objective(x1) <= angular_objective(x2):
                hi = x2
            else:
                lo = x1
        if abs(gain-angular_objective((lo+hi)/2)) > 1e-12:
            raise ArithmeticError(f"Gaussian angular and KKT values differ at b={b}")
        relative_errors.append(abs(approximation/gap-1))
        print(f"{b:3}   {gap:16.10g}  {approximation:16.10g}  {divergence/(4*b):16.10g}")
    if not relative_errors[2] < relative_errors[1] < relative_errors[0] or relative_errors[2] > .005:
        raise ArithmeticError("Large-budget relative-gap check failed")


def moderate_slope_check():
    """Compare Proposition 4.3 against finite-width optima at B=n."""
    def mean_chi(k):
        return exp(lgamma((k+1)/2)-lgamma(k/2)-log(k/2)/2)

    c = sqrt(np.sum(MASS**2/THETA))
    largest = np.max(MASS/(c*THETA))
    quadrature = leggauss(128)
    print("Moderate slope B=n: lower bound, computed gain, upper bound")
    for n in (256, 1024):
        _, sphere_gain = solve_hinge(n,log(n),quadrature)
        (_, gaussian_gain, gaussian_polar), _ = checked_result(n,log(n)/n)
        for model, rho, free, ray in [("sphere",mean_chi(n),sphere_gain,1.0),
                                     ("Gaussian",1.0,gaussian_gain,gaussian_polar)]:
            for kind, linear, scale, k_min, value in [
                    ("free",c,largest,n//2,free), ("ray",1.0,1.0,n,ray)]:
                upper = rho*linear/mean_chi(k_min)
                lower = ((rho*linear-scale*sqrt(pi/(2*n)))
                         /(1+scale*sqrt(2*log(n)/n)))
                if n < upper or not lower-2e-12 <= value <= upper+2e-12:
                    raise ArithmeticError(f"Moderate-slope bound failed: {n}, {model}, {kind}")
                print(f"{n:5} {model:8} {kind:4} {lower:.8f}  {value:.8f}  {upper:.8f}")


def main():
    results = {}
    largest_error = 0.0
    print("b          n        ratio           gain          polar            gap")
    for b in EXPONENTS:
        for n in DIMENSIONS:
            row, error = checked_result(n, b)
            results[n, b] = row
            largest_error = max(largest_error, error)
            print(f"{b:.2f}   {n:7}   {row[0]:.9f}    {row[1]:.9f}    "
                  f"{row[2]:.9f}    {row[1] - row[2]:.9f}")
        limit = gaussian_limit(b)
        print(f"{b:.2f}     limit   {limit[0]:.9f}    {limit[1]:.9f}    "
              f"{limit[2]:.9f}    {limit[1] - limit[2]:.9f}")
    print(f"Maximum independent objective, scaled tail, or gradient discrepancy: {largest_error:.3g}")
    linear_profile_check()
    large_budget_check()
    moderate_slope_check()
    plot(results, Path("radial_figure.pdf"))


if __name__ == "__main__":
    main()
