"""Generate the three paper figures from finite-width quadratures and checkpoint summaries."""
import argparse
from pathlib import Path
import sys

from radial_check import EXPONENTS, checked_result, plot
from threshold_check import main as render_threshold

EXPERIMENTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(EXPERIMENTS / "figures"))
from figure_type1 import embed_as_type1
from plot_endpoint import render as render_endpoint


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=EXPERIMENTS / "data" / "main-study",
                        help="Directory containing summary.json and checkpoint_contrasts.csv")
    parser.add_argument("--output-dir", type=Path, default=Path("generated-figures"))
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    results = {
        (width, rate): checked_result(width, rate)[0]
        for width in (256, 1024)
        for rate in EXPONENTS
    }
    radial = args.output_dir / "radial-transition.pdf"
    threshold = args.output_dir / "threshold_figure.pdf"
    plot(results, radial, mark_transition=True)
    render_threshold(threshold)
    embed_as_type1(radial)
    embed_as_type1(threshold)
    render_endpoint(args.data, args.output_dir / "frozen-probes-768.pdf")


if __name__ == "__main__":
    main()
