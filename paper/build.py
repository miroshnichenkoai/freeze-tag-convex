import re
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from PIL import Image

HERE = Path(__file__).resolve().parent
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
WIDTHS = {1: 100, 2: 100, 3: 100, 4: 100}
PAGE_MM = 297
MARGIN_MM = 14
DPI = 40
INK_LEVEL = 200
LARGEST_GAP_MM = 40
MARKUP = re.compile(r"(<head>.*?</head>|<pre.*?</pre>|<[^>]+>)", re.S)
FORMULA = re.compile(r"\S+(?:\s(?:[-+=≤≥≠]|&lt;|&gt;)\s\S+)+")


def keep_formulas_whole(html: str) -> str:
    pieces = MARKUP.split(html)
    return "".join(piece if index % 2 else FORMULA.sub(r'<span class="formula">\g<0></span>', piece)
                   for index, piece in enumerate(pieces))


def page_html(folder: Path) -> str:
    raw = folder / "raw.html"
    subprocess.run(["pandoc", "paper.md", "-f", "gfm-tex_math_dollars", "-t", "html5", "-s", "--embed-resources", "--css", "style.css",
                    "--syntax-highlighting=none", "--metadata", "title=Four robots are the worst case", "--metadata", "lang=en",
                    "-o", str(raw)], cwd=HERE, check=True)
    body = re.sub(r"<header id=\"title-block-header\">.*?</header>", "", raw.read_text(), flags=re.S)
    rules = "".join(f'img[alt="Figure {n}"]{{width:{width}%;max-width:{width}%;max-height:none}}' for n, width in WIDTHS.items())
    return keep_formulas_whole(body).replace("</head>", f"<style>{rules}</style></head>", 1)


def gaps(pdf: Path, folder: Path) -> list[int]:
    subprocess.run(["pdftoppm", "-r", str(DPI), "-gray", "-png", str(pdf), str(folder / "p")], check=True)
    pages = [np.asarray(Image.open(image)) for image in sorted(folder.glob("p-*.png"))]
    ends = [(np.where(page.min(axis=1) < INK_LEVEL)[0][-1] + 1) / page.shape[0] for page in pages]
    return [max(0, round(PAGE_MM * (1 - end) - MARGIN_MM)) for end in ends]


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        page = folder / "page.html"
        page.write_text(page_html(folder))
        subprocess.run([CHROME, "--headless=new", "--disable-gpu", f"--user-data-dir={folder}/profile", "--no-pdf-header-footer",
                        f"--print-to-pdf={HERE / 'paper.pdf'}", f"file://{page}"], check=True, capture_output=True)
        found = gaps(HERE / "paper.pdf", folder)
    print(f"gaps_mm={found}")
    if max(found[:-1]) > LARGEST_GAP_MM:
        raise ValueError(f"blank area of {max(found[:-1])} mm, limit {LARGEST_GAP_MM}: {found}")


if __name__ == "__main__":
    main()
