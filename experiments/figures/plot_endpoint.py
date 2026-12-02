"""Render the two preregistered endpoint contrasts from the long768 analysis."""

import csv
import json
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "theory"))
from figure_fonts import BOLD, REGULAR, figure_canvas
from figure_type1 import embed_as_type1


def estimates(folder):
    with (folder / "checkpoint_contrasts.csv").open(newline="") as stream:
        rows = {
            (row["seed"], row["contrast"]): row
            for row in csv.DictReader(stream)
            if row["panel"] == "both" and row["step"] == "768"
        }
    primary = json.loads((folder / "summary.json").read_text())["co_primary"]
    seeds = sorted({seed for seed, _ in rows if seed != "all_fixed"})
    if len(seeds) != 3:
        raise ValueError("Expected the three training seeds in the long768 protocol.")
    panels = {}
    for contrast in ("G", "R"):
        panel = [
            tuple(1e6 * float(rows[seed, contrast][key]) for key in ("mean", "lo95", "hi95"))
            for seed in seeds
        ]
        total = primary[contrast]
        if abs(sum(item[0] for item in panel) / len(panel) - 1e6 * total["mean"]) > 1e-8:
            raise ValueError("Seed averages do not match the endpoint summary.")
        panel.append(tuple(1e6 * total[key] for key in ("mean", "simul_lo95", "simul_hi95")))
        panels[contrast] = panel
    return seeds, panels


def render(folder, output):
    seeds, panels = estimates(folder)
    pdf = figure_canvas(output, (480, 148))
    pdf.setTitle("Paired one-step comparisons at training step 768")
    pdf.translate(0, 14)
    ink, accent, grid, muted = map(HexColor, ("#162E3E", "#006C72", "#DFE5E8", "#57656D"))
    ordinates = (98, 78, 58, 31)
    pdf.setFont(BOLD, 10)
    pdf.setFillColor(ink)
    pdf.drawString(1, 119, "Training seed")
    for index, label in enumerate([*seeds, "Fixed-seed mean"]):
        pdf.setFont(BOLD if index == 3 else REGULAR, 9)
        pdf.drawString(1, ordinates[index] - 3, label)
    for contrast, title, left, width in (
        ("G", "Cross entropy: polar minus two-block", 80, 180),
        ("R", "Even cost: rotated minus original", 286, 180),
    ):
        # Identical scales let the reader compare magnitudes across panels.
        def pos(value):
            return left + width * (value + 32) / 40
        pdf.setFont(BOLD, 10)
        pdf.setFillColor(ink)
        pdf.drawString(left, 119, title)
        for tick in (-30, -20, -10, 0):
            x = pos(tick)
            pdf.setLineWidth(0.85 if tick == 0 else 0.4)
            pdf.setStrokeColor(muted if tick == 0 else grid)
            pdf.line(x, 22, x, 107)
            pdf.setFont(REGULAR, 9)
            pdf.setFillColor(muted)
            pdf.drawCentredString(x, 10, str(tick).replace("-", "\N{MINUS SIGN}"))
        pdf.setStrokeColor(grid)
        pdf.setLineWidth(0.5)
        pdf.line(left, 44, left + width, 44)
        for index, ((mean, lo, hi), y) in enumerate(zip(panels[contrast], ordinates)):
            if not -32 < lo <= mean <= hi < 8:
                raise ValueError(f"Interval outside endpoint figure scale: {[lo, mean, hi]}")
            pooled = index == 3
            color = accent if pooled else ink
            pdf.setStrokeColor(color)
            pdf.setFillColor(color)
            pdf.setLineWidth(1.6 if pooled else 1)
            pdf.line(pos(lo), y, pos(hi), y)
            for x in (pos(lo), pos(hi)):
                pdf.line(x, y - 2.6, x, y + 2.6)
            x = pos(mean)
            if pooled:
                marker = pdf.beginPath()
                marker.moveTo(x, y + 3.7)
                for point in ((x + 3.7, y), (x, y - 3.7), (x - 3.7, y)):
                    marker.lineTo(*point)
                marker.close()
                pdf.drawPath(marker, fill=1, stroke=0)
            else:
                pdf.circle(x, y, 2.5, fill=1, stroke=0)
        pdf.setFont(REGULAR, 9)
        pdf.setFillColor(muted)
        pdf.drawCentredString(left + width / 2, -4, "Difference (10\N{SUPERSCRIPT MINUS}\N{SUPERSCRIPT SIX} nat/token)")
    pdf.save()
    embed_as_type1(output)
