import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
WIDTHS = {1: 78, 2: 82, 3: 82, 4: 82}


def page_html(folder: Path) -> str:
    raw = folder / "raw.html"
    subprocess.run(["pandoc", "paper.md", "-f", "gfm-tex_math_dollars", "-t", "html5", "-s", "--embed-resources", "--css", "style.css",
                    "--syntax-highlighting=none", "--metadata", "title=Four robots are the worst case", "--metadata", "lang=en",
                    "-o", str(raw)], cwd=HERE, check=True)
    body = re.sub(r"<header id=\"title-block-header\">.*?</header>", "", raw.read_text(), flags=re.S)
    rules = "".join(f'img[alt="Figure {n}"]{{width:{width}%;max-width:{width}%;max-height:none}}' for n, width in WIDTHS.items())
    return body.replace("</head>", f"<style>{rules}</style></head>", 1)


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        page = folder / "page.html"
        page.write_text(page_html(folder))
        subprocess.run([CHROME, "--headless=new", "--disable-gpu", f"--user-data-dir={folder}/profile", "--no-pdf-header-footer",
                        f"--print-to-pdf={HERE / 'paper.pdf'}", f"file://{page}"], check=True, capture_output=True)


if __name__ == "__main__":
    main()
