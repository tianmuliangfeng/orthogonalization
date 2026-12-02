"""Exact two-band thresholds at A = 0. Run with Python 3, NumPy, ReportLab.

Prints quadrature and log-tail checks and saves the figure in the working directory.
"""
from pathlib import Path
from math import copysign, exp, expm1, lgamma, log, log1p, log10, pi

import numpy as np
from reportlab.lib.colors import HexColor

def beta_fraction(a, b, x):
    """Modified Lentz continued fraction for the regularized incomplete beta."""
    def nonzero(v):
        return v if abs(v) > 1e-290 else copysign(1e-290, v)

    c = 1.0
    d = 1 / nonzero(1 - (a+b)*x/(a+1))
    value = d
    for m in range(1, 2048):
        j = 2 * m
        for h in (m*(b-m)*x/((a+j-1)*(a+j)), -(a+m)*(a+b+m)*x/((a+j)*(a+j+1))):
            d = 1 / nonzero(1 + h*d)
            c = nonzero(1 + h/c)
            correction = d*c
            value *= correction
        if abs(correction-1) < 4e-15:
            return value
    raise ArithmeticError("Incomplete beta failed to converge")


def beta_tail(a, b, x):
    if x == 0 or x == 1:
        return 1 - x
    factor = exp(lgamma(a+b)-lgamma(a)-lgamma(b) + a*log(x) + b*log1p(-x))
    if x < (a+1)/(a+b+2):
        return 1 - factor * beta_fraction(a, b, x) / a
    return factor * beta_fraction(b, a, 1-x) / b


def threshold(n, k, nodes, weights):
    a, b = k/2, (n-k)/2
    target = 2*k/(n+k)
    left, right = 0.0, target
    for _ in range(64):
        q = (left+right)/2
        if (k/n)*beta_tail(a+1,b,q) < target*beta_tail(a,b,q):
            left = q
        else:
            right = q
    q = (left+right)/2
    mass = beta_tail(a,b,q)
    # Check both tail integrals directly with independent Gauss-Legendre nodes.
    x = q + (1-q)*nodes**2
    log_density = ((a-1)*np.log(x) + (b-1)*np.log1p(-x)
                   + lgamma(a+b)-lgamma(a)-lgamma(b))
    terms = weights * (2*(1-q)*nodes) * np.exp(log_density)
    relative_error = max(abs(terms.sum()/mass - 1),
                         abs((terms@x)/(terms.sum()*target) - 1))
    if relative_error > 1e-9:
        raise ArithmeticError(f"Quadrature error for n={n}, k={k}: {relative_error:g}")
    return 1/mass, relative_error


def beta_tail_moments(a, b, x):
    """Log tail and conditional mean from the incomplete-beta continued fraction."""
    kernel = lgamma(a+b)-lgamma(a)-lgamma(b) + a*log(x) + b*log1p(-x)
    if x >= (a+1)/(a+b+2):
        fraction = beta_fraction(b, a, 1-x)/b
        return kernel + log(fraction), (a+1/fraction)/(a+b)
    log_lower = kernel + log(beta_fraction(a, b, x)/a)
    log_mass = log(-expm1(log_lower))
    return log_mass, (a+exp(kernel-log_mass))/(a+b)


def integer_tail_moments(a, b, x):
    """Independent incomplete-beta evaluation by a binomial probability sum."""
    if not (float(a).is_integer() and float(b).is_integer()):
        raise ValueError("The binomial representation requires integer shapes")
    a, b = int(a), int(b)
    trials, last = a+b-1, a-1

    def log_term(j, p):
        return (lgamma(trials+1)-lgamma(j+1)-lgamma(trials-j+1)
                + j*log(p) + (trials-j)*log1p(-p))

    def relative_left(j, p):
        # The terms decrease when stepping left from j on this side of the mode.
        term = total = 1.0
        for i in range(j, 0, -1):
            term *= i*(1-p)/((trials-i+1)*p)
            total += term
            if term < 1e-16*total:
                break
        return total

    if last < (trials+1)*x:
        total = relative_left(last, x)
        log_mass = log_term(last, x)+log(total)
        boundary_share = 1/total
    else:
        j = trials-last-1
        log_complement = log_term(j, 1-x)+log(relative_left(j, 1-x))
        log_mass = log(-expm1(log_complement))
        boundary_share = exp(log_term(last,x)-log_mass)
    # The incomplete-beta moment recurrence expresses the excess mean
    # above a/(a+b) through the boundary binomial term divided by the tail.
    conditional_mean = (a + b*x*boundary_share)/(a+b)
    return log_mass, conditional_mean


def log_threshold(n, k, s, moments):
    """Invert the upper conditional mean for an arbitrary two-level mass s."""
    lo, hi = 0.0, s
    for _ in range(52):
        q = (lo+hi)/2
        if moments(k/2,(n-k)/2,q)[1] < s:
            lo = q
        else:
            hi = q
    return -moments(k/2,(n-k)/2,(lo+hi)/2)[0]


def log_prefactor(n, theta, s):
    return log(s-theta) + 0.5*log(pi*n/(theta*(1-theta)))-1


def sharp_factor_checks():
    print("k=2 identity: independent binomial tail inversion")
    for n, s in [(32, 0.2), (128, 0.5), (1024, 0.8)]:
        theta = 2/n
        numerical = log_threshold(n, 2, s, integer_tail_moments)
        half_log_det = log(s/theta)+(n-2)/2*log((1-s)/(1-theta))
        relative_error = abs(expm1(numerical+half_log_det-log(n*s/2)))
        if relative_error > 2e-11:
            raise ArithmeticError(f"k=2 identity failed at n={n}: {relative_error:g}")
        print(f"n={n:4}, s={s:.2f}, K sqrt(det T)={exp(numerical+half_log_det):.9f}")

    print("Growing upper eigenspace: k=sqrt(n), s=1/2, exact/asymptotic K")
    ratios = []
    for k in (8, 16, 32, 64, 128, 256):
        n, s = k*k, 0.5
        theta = k/n
        half_log_det = (k*log(s/theta)+(n-k)*log((1-s)/(1-theta)))/2
        exact = log_threshold(n, k, s, integer_tail_moments)
        check = log_threshold(n, k, s, beta_tail_moments)
        if abs(exact-check) > 2e-8:
            raise ArithmeticError(f"Log-tail disagreement for growing k={k}")
        ratios.append(exp(exact+half_log_det-log_prefactor(n, theta, s)))
        print(f"n={n:6}, k={k:4}, ratio={ratios[-1]:.8f}")
    if abs(ratios[-1]-1) > 0.006 or abs(ratios[-1]-1) >= abs(ratios[0]-1):
        raise ArithmeticError("Growing-spike prefactor check failed")

    kappa = 2.0
    theta_star = 1/log(kappa)-1/(kappa-1)
    s_star = kappa*theta_star/(1+(kappa-1)*theta_star)
    log_specht = log1p((kappa-1)*theta_star)-theta_star*log(kappa)
    print("Condition number two: exact vertex threshold / worst-case equivalent")
    for n in (64, 256, 1024, 8192, 32768):
        if n <= 1024:
            indices = range(1, n)
            label = "all multiplicities"
        else:
            center = round(n*theta_star)
            indices = range(center-3, center+4)
            label = "seven central candidates"
        best, best_k = -float("inf"), 0
        for k in indices:
            theta = k/n
            s = kappa*theta/(1+(kappa-1)*theta)
            value = log_threshold(n, k, s, beta_tail_moments)
            if value > best:
                best, best_k = value, k
        # Integer shape parameters permit an independent check next to theta_star.
        k = 2*round(n*theta_star/2)
        s = kappa*k/(n+(kappa-1)*k)
        if abs(log_threshold(n,k,s,beta_tail_moments)
               - log_threshold(n,k,s,integer_tail_moments)) > 2e-8:
            raise ArithmeticError(f"Vertex tail disagreement at n={n}")
        ratio = exp(best-n*log_specht/2-log_prefactor(n,theta_star,s_star))
        print(f"n={n:6}, k={best_k:5}, ratio={ratio:.8f} ({label})")
        if n == 32768 and abs(ratio-1) > 0.005:
            raise ArithmeticError("Fixed-condition envelope check failed")


def figure(rows, destination=None):
    if __package__:
        from .figure_fonts import BOLD, REGULAR, figure_canvas
    else:
        from figure_fonts import BOLD, REGULAR, figure_canvas

    if destination is None:
        destination = Path("threshold_figure.pdf")
    pdf = figure_canvas(destination, (780, 368))
    pdf.setTitle("Exact curvature thresholds at condition number 2")
    ink, muted, gray = map(HexColor, ("#17232F","#45596C","#DFE5EA"))
    spike, bulk = map(HexColor, ("#166C75","#AF4816"))

    def label(x,y,s,size=12,color=ink,bold=False):
        pdf.setFont(BOLD if bold else REGULAR, size)
        pdf.setFillColor(color)
        pdf.drawString(x,y,s)

    label(34,338,"Exact curvature thresholds at condition number 2",17,bold=True)
    label(34,319,"Lower kink slope A = 0. K = minimum upper slope divided by the sum of the singular values.",12,muted)
    rate = (log(1.5)-log(2)/2)/2
    for p,origin,title,axis,limit,ticks in (
        (0,70,"Normalized threshold","log10 K",15,(0,3,6,9,12,15)),
        (1,447,"Exponential growth rate","(ln K) / n",.090,(0,.02,.04,.06,.08))):
        width, height, y0 = 280, 166, 97
        label(origin,291,title,14,bold=True)
        label(origin,275,axis,12,muted)
        pdf.setFont(REGULAR, 12)
        for tick in ticks:
            y = y0+height*tick/limit
            pdf.setStrokeColor(gray)
            pdf.setLineWidth(.55)
            pdf.line(origin,y,origin+width,y)
            pdf.drawRightString(origin-7,y-4,f"{tick:g}")
        if p==1:
            y = y0+height*rate/limit
            pdf.setStrokeColor(muted)
            pdf.setDash(4,3)
            pdf.line(origin,y,origin+width,y)
            pdf.setDash()
        for j,color in ((1,spike),(2,bulk)):
            points = []
            for i,row in enumerate(rows):
                value = log10(row[j]) if p==0 else log(row[j])/row[0]
                points.append((origin+width*i/(len(rows)-1), y0+height*value/limit))
            pdf.setStrokeColor(color)
            pdf.setFillColor(color)
            pdf.setLineWidth(1.7)
            for start,end in zip(points,points[1:]):
                pdf.line(*start,*end)
            for x,y in points:
                pdf.circle(x,y,2.6,stroke=0,fill=1)
        pdf.setFillColor(muted)
        pdf.setFont(REGULAR, 12)
        for i,(n,*_) in enumerate(rows):
            pdf.drawCentredString(origin+width*i/(len(rows)-1),y0-14,str(n))
        pdf.setFont(REGULAR, 12)
        pdf.drawCentredString(origin+width/2,y0-32,"Input dimension n")
    entries = ((spike, "One singular value equals 2"),
               (bulk, "Half the singular values equal 2"))
    widths = [30 + pdf.stringWidth(text, REGULAR, 12) for _, text in entries]
    legend_gap = 38
    x = (780 - sum(widths) - legend_gap) / 2
    for (color, text), item_width in zip(entries, widths):
        pdf.setStrokeColor(color)
        pdf.setFillColor(color)
        pdf.setLineWidth(1.8)
        pdf.line(x, 42, x + 22, 42)
        pdf.circle(x + 11, 42, 2.5, stroke=0, fill=1)
        label(x + 30, 38, text)
        x += item_width + legend_gap
    label(34,15,f"Remaining singular values equal 1. The dashed line gives the equal-block limit, ln(9/8) / 4 = {rate:.5f}.",12,muted)
    pdf.save()


def main(destination=None):
    grid, weights = np.polynomial.legendre.leggauss(192)
    nodes, weights = (1+grid)/2, weights/2
    rows, errors = [], []
    print("n         K(k=1)         K(k=n/2)    ln(K_bulk)/n")
    for n in (16,32,64,128,256,512,1024):
        one, err_one = threshold(n,1,nodes,weights)
        half, err_half = threshold(n,n//2,nodes,weights)
        rows.append((n,one,half))
        errors.extend((err_one,err_half))
        print(f"{n:<6} {one:>12.9g}  {half:>16.10g}  {log(half)/n:>13.9g}")
    print(f"Maximum relative quadrature discrepancy: {max(errors):.3g}")
    sharp_factor_checks()
    figure(rows, destination)


if __name__ == "__main__":
    main()

