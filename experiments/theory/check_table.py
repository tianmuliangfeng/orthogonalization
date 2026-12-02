"""Reproduce the matched-radius table with Python 3, NumPy and ReportLab."""
from math import exp, log

from numpy import max as array_max
from numpy.polynomial.legendre import leggauss

# Use the manuscript's checked solvers, including their independent residual tests.
from radial_check import checked_result
from shell_check import solve_shell


def main():
    rules = [leggauss(order) for order in (112, 176)]
    rows = [(width, log(budget) / width) for width in (256, 1024)
            for budget in (16, width)]
    rows.extend((256, rate) for rate in (0.01, log(9 / 8) / 4, 0.06))
    print("width   slope       log(slope)/n   shell gap     Gaussian gap   max discrepancy")
    for width, rate in rows:
        coarse, residual_coarse = solve_shell(width, rate, rules[0])
        fine, residual_fine = solve_shell(width, rate, rules[1])
        gaussian, gaussian_residual = checked_result(width, rate)
        shell_gap = fine[1] - fine[2]
        gaussian_gap = gaussian[1] - gaussian[2]
        discrepancy = max(float(array_max(abs(coarse - fine))),
                          residual_coarse, residual_fine, gaussian_residual)
        if discrepancy > 1e-9:
            raise ArithmeticError(f"Residual {discrepancy:g} at rate {rate:g}")
        print(f"{width:5}   {exp(width * rate):9.3g}   {rate:.9f}    "
              f"{shell_gap:.9f}   {gaussian_gap:.9f}   {discrepancy:.3g}")


if __name__ == "__main__":
    main()
