"""CPU check for Proposition 6.4 along b_n=sqrt(n), for flat gradients only.

Take G=I/n. Averaging orthogonal conjugates of Q preserves its linear gain
and decreases its convex penalty, so the free and polar optima coincide.
With R=chi_n/sqrt(n) and B=exp(n*b), the gain at tI is
t-B*E[(t*R-1)_+]. Stationarity gives B*E[R;R>1/t]=1, and the optimal
gain equals P(R>1/t)/E[R;R>1/t]. This special case allows a direct check
of the joint leading scale; the general proposition quantifies over spectra.
"""

from math import erfc, exp, fsum, isclose, lgamma, log, pi, sqrt


def endpoint_factor(shape, x):
    """Return J=Gamma(shape,x)/(x**(shape-1)*exp(-x)), for far upper tails."""
    if x < max(64, 2 * shape):
        raise ValueError("This endpoint expansion is for x >= max(64, 2*shape)")
    terms = [1.0]
    term = 1.0
    for j in range(1, 256):
        # Integration by parts gives J(s,x)=1+(s-1)*J(s-1,x)/x.
        term *= (shape - j) / x
        # The omitted remainder is term*J(shape-j,x). The integral
        # J(s,x)=int_0^inf exp(-v)*(1+v/x)**(s-1) dv is at most 2 here.
        if abs(term) < 2e-16:
            return fsum(terms)
        terms.append(term)
    raise ArithmeticError("Endpoint expansion did not meet its error bound")


def optimum(n, log_budget):
    shape = n / 2
    # x=n/(2*t**2), X=n*R**2/2 ~ Gamma(shape,1).
    def log_stationarity(x):
        return (log_budget - x + (shape - 0.5) * log(x)
                + log(endpoint_factor(shape + 0.5, x))
                - lgamma(shape) - 0.5 * log(shape))

    lo = max(64.0, n + 1.0)
    if log_stationarity(lo) <= 0:
        raise ValueError("Choose a slope in the far-tail regime")
    hi = max(2 * lo, log_budget)
    while log_stationarity(hi) > 0:
        hi *= 2
    for _ in range(70):
        mid = (lo + hi) / 2
        if log_stationarity(mid) > 0:
            lo = mid
        else:
            hi = mid
    x = (lo + hi) / 2
    t = sqrt(shape / x)
    gain = t * endpoint_factor(shape, x) / endpoint_factor(shape + 0.5, x)
    return t, gain


def main():
    # Exact Rayleigh reference: Gamma(3/2,x)=sqrt(x)*exp(-x)
    # + sqrt(pi)*erfc(sqrt(x))/2, and Gamma(1,x)=exp(-x).
    x = 100.0
    tail_moment = sqrt(x) * exp(-x) + sqrt(pi) * erfc(sqrt(x)) / 2
    step, gain = optimum(2, -log(tail_moment))
    assert isclose(step, 1 / sqrt(x), rel_tol=1e-13)
    assert isclose(gain, exp(-x) / tail_moment, rel_tol=1e-13)
    print("Rayleigh reference agrees. Flat gradient G=I/n; hinge slope log B=n*b_n.")
    print("       n       b_n      free=polar gain      sqrt(2*b_n)*gain")
    for n in (16, 64, 256, 1024, 4096, 16384, 65536):
        b = sqrt(n)
        _, gain = optimum(n, n * b)
        print(f"{n:8d}  {b:8.1f}      {gain:.10f}          {sqrt(2*b)*gain:.10f}")


if __name__ == "__main__":
    main()
