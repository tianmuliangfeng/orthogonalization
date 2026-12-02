"""Create figure canvases with embedded Times New Roman regular and bold."""

import os
from pathlib import Path

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


REGULAR = "TimesNewRomanPSMT"
BOLD = "TimesNewRomanPS-BoldMT"


def figure_canvas(destination, page_size):
    """Set MUON_FIGURE_FONT_DIR to use a local directory of Times New Roman TTFs."""
    override = os.environ.get("MUON_FIGURE_FONT_DIR")
    directories = [Path(override).expanduser()] if override else [
        Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts",
        Path("/System/Library/Fonts/Supplemental"),
        Path("/Library/Fonts"),
        Path.home() / "Library/Fonts",
        Path("/usr/share/fonts/truetype/msttcorefonts"),
    ]
    for name, filenames in (
        (REGULAR, ("times.ttf", "Times New Roman.ttf", "Times_New_Roman.ttf")),
        (BOLD, ("timesbd.ttf", "Times New Roman Bold.ttf", "Times_New_Roman_Bold.ttf")),
    ):
        for path in (directory / filename for directory in directories for filename in filenames):
            if path.is_file():
                font = TTFont(name, str(path))
                if font.face.name.decode("ascii") != name:
                    raise ValueError(f"Expected {name} in {path}, found {font.face.name!r}")
                pdfmetrics.registerFont(font)
                break
        else:
            raise FileNotFoundError(
                f"Could not find {name}. Set MUON_FIGURE_FONT_DIR to the directory "
                "containing the Times New Roman regular and bold TrueType files."
            )
    return Canvas(str(destination), pagesize=page_size, invariant=True, initialFontName=REGULAR)
