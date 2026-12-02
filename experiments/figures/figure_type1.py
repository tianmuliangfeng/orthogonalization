"""Embed the ReportLab Times New Roman subsets as Type 1C for the ICML PDF.

Only glyphs already embedded by ReportLab are used. Keep its text positioning,
widths and ToUnicode maps, and express the quadratic outlines as cubic curves.
"""

from io import BytesIO
from pathlib import Path

from fontTools.fontBuilder import FontBuilder
from fontTools.pens.t2CharStringPen import T2CharStringPen
from fontTools.pens.transformPen import TransformPen
from fontTools.ttLib import TTFont
from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, DecodedStreamObject, DictionaryObject, NameObject, NumberObject


def embed_as_type1(path):
    path = Path(path)
    writer = PdfWriter(clone_from=PdfReader(BytesIO(path.read_bytes())))
    for ref in writer.pages[0]["/Resources"]["/Font"].get_object().values():
        font = ref.get_object()
        if font["/Subtype"] == "/Type1":
            continue
        name = str(font["/BaseFont"])[1:]
        if name.partition("+")[2] not in ("TimesNewRomanPSMT", "TimesNewRomanPS-BoldMT"):
            raise ValueError(f"Unexpected figure font {name}")
        descriptor = font["/FontDescriptor"]
        tt = TTFont(BytesIO(descriptor["/FontFile2"].get_data()))
        glyphs = tt.getGlyphSet()
        order = tt.getGlyphOrder()
        scale = 1000 / tt["head"].unitsPerEm
        strings = {}
        for glyph_name in order:
            glyph = glyphs[glyph_name]
            pen = T2CharStringPen(round(glyph.width * scale), glyphs, roundTolerance=0)
            glyph.draw(TransformPen(pen, (scale, 0, 0, scale, 0, 0)))
            strings[glyph_name] = pen.getCharString()
        builder = FontBuilder(1000, isTTF=False)
        builder.setupGlyphOrder(order)
        builder.setupCFF(name, {"FullName": name, "FamilyName": "Times New Roman"}, strings, {})
        data = builder.font["CFF "].compile(builder.font)
        stream = DecodedStreamObject()
        stream.set_data(data)
        stream = stream.flate_encode()
        stream[NameObject("/Subtype")] = NameObject("/Type1C")
        del descriptor["/FontFile2"]
        descriptor[NameObject("/FontFile3")] = writer._add_object(stream)
        # ReportLab maps its own one-byte PDF character codes in a Mac cmap.
        differences = ArrayObject()
        for code, glyph_name in sorted(tt["cmap"].tables[0].cmap.items()):
            differences.extend((NumberObject(code), NameObject("/" + glyph_name)))
        font[NameObject("/Encoding")] = DictionaryObject({
            NameObject("/Type"): NameObject("/Encoding"),
            NameObject("/Differences"): differences,
        })
        font[NameObject("/Subtype")] = NameObject("/Type1")
    writer.compress_identical_objects(remove_identicals=True, remove_orphans=True)
    buffer = BytesIO()
    writer.write(buffer)
    path.write_bytes(buffer.getvalue())
