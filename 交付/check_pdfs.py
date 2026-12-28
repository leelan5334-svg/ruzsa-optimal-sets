"""Check a local PDF with two independent PDF libraries. No network access."""
from collections import Counter
from contextlib import nullcontext
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.parse import urlsplit
from zipfile import ZipFile

import pdfplumber
from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def inspect(data, stem, n):
    reader = PdfReader(BytesIO(data), strict=True)
    check(not reader.is_encrypted and reader.metadata.title, stem)
    check(len(reader.pages) == n, stem)
    dest = reader.named_destinations
    for name, x in dest.items():
        idx = reader.get_destination_page_number(x)
        check(idx is not None and 0 <= idx < n, (stem, name))
    out = Counter()
    gaps = []
    fonts = {}
    with pdfplumber.open(BytesIO(data)) as doc:
        check(len(doc.pages) == n, stem)
        for i, (pg, ref) in enumerate(zip(doc.pages, reader.pages), start=1):
            place = f"{stem} page {i}"
            check(len(pg.chars) >= 300, f"Little text at {place}")
            check(not any("\ufffd" in c["text"] or "(cid:" in c["text"] or "\0" in c["text"]
                          for c in pg.chars), f"Unmapped glyph at {place}")
            gap = min(min(c["x0"], pg.width-c["x1"], c["top"], pg.height-c["bottom"]) for c in pg.chars)
            check(gap > 15, f"Text too close to page edge at {place}")
            gaps.append(gap)
            out["pages"] += 1
            out["glyphs"] += len(pg.chars)
            for entry in ref["/Resources"]["/Font"].values():
                font = entry.get_object()
                if font["/Subtype"] == "/Type0":
                    font = font["/DescendantFonts"][0].get_object()
                face = str(font["/BaseFont"])[1:]
                if "/FontDescriptor" in font:
                    descriptor = font["/FontDescriptor"]
                    fonts[face] = any("/FontFile"+s in descriptor for s in ("","2","3"))
                else:
                    fonts[face] = False
            for entry in (ref.annotations or []):
                link = entry.get_object()
                check(link["/Subtype"] == "/Link", f"Unexpected annotation at {place}")
                x1,y1,x2,y2 = link["/Rect"]
                check(0 <= x1 < x2 <= pg.width and 0 <= y1 < y2 <= pg.height, f"Link box at {place}")
                action = link["/A"]
                if action["/S"] == "/GoTo":
                    check(action["/D"] in dest, f"Missing hyperlink target at {place}")
                    out["internal"] += 1
                elif action["/S"] == "/URI":
                    parsed = urlsplit(action["/URI"])
                    check(parsed.scheme in ("http","https") and parsed.hostname, f"Link URI at {place}")
                    out["external"] += 1
                else:
                    raise ValueError(f"Unexpected action at {place}")
    absent = {font for font, ok in fonts.items() if not ok}
    check(absent <= {"Helvetica", "Times-Roman", "Courier"}, (stem, absent))
    info = [reader.metadata.title, f"  {stem}.pdf   sha256 {sha256(data).hexdigest()}",
            f"  {n} 页，{out['glyphs']} 个字符，最小文字页边距 {min(gaps):.1f} pt。",
            f"  {out['internal']} 个内部跳转，{out['external']} 个外链框，{len(dest)} 个命名目标。",
            f"  嵌入字体资源 {sum(fonts.values())} 项。标准字体资源 {', '.join(sorted(absent)) or '无'}。"]
    return info, out



if __name__=='__main__':
    for name, pages in {'affine-stabilizers.pdf': 8}.items():
        file=HERE.parent/'problems'/'RuzsaOrbit'/'output'/'pdf'/name
        info,stats=inspect(file.read_bytes(),file.stem,pages)
        print('\n'.join(info))
