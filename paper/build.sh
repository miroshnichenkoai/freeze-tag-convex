#!/bin/bash
set -eu
cd "$(dirname "$0")"
for figure in 1 2 3 4; do python3 "figures/figure$figure.py"; done
work=$(mktemp -d)
pandoc article.md -f gfm-tex_math_dollars -t html5 -s --embed-resources --css style.css --metadata title="Four Robots Are the Worst Case" -o "$work/article.html"
python3 - "$work/article.html" <<'P'
import re
import sys
from pathlib import Path

page = Path(sys.argv[1])
page.write_text(re.sub(r'<header id="title-block-header">.*?</header>', "", page.read_text(), flags=re.S))
P
"${CHROME:-/Applications/Google Chrome.app/Contents/MacOS/Google Chrome}" --headless=new --disable-gpu --user-data-dir="$work/profile" --no-pdf-header-footer --print-to-pdf="$PWD/article.pdf" "file://$work/article.html"
