#!/usr/bin/env bash
# build.sh — 4_writeup_for_turok.md → PDF, ready to send.
#
#   ./build.sh            # build _build/$BASE.pdf
#   ./build.sh --tex      # stop at LaTeX, for inspection
#
# The internal header (everything above the first '## ') is stripped, as the
# header itself instructs: it carries version history and register rules that
# are for us, not for the recipients.
set -euo pipefail
cd "$(dirname "$0")"

SRC="${SRC:-../8_letter_to_send.md}"
OUT="${OUT:-_build}"
BASE=$(basename "$SRC" .md)
mkdir -p "$OUT"

TITLE=$(sed -n '1s/^# //p' "$SRC")
VERSION="${VERSION:-$(date '+%-d %B %Y')}"

# Body starts at the first '## '.
awk '/^## /{f=1} f' "$SRC" > "$OUT/body.md"

PANDOC_ARGS=(
  "$OUT/body.md"
  --standalone
  --from=markdown+tex_math_dollars+pipe_tables+backtick_code_blocks
  --resource-path="$(dirname "$SRC")"
  --lua-filter=turok.lua
  --include-in-header=preamble.tex
  --shift-heading-level-by=-1
  --toc --toc-depth=1
  -V documentclass=article
  -V papersize=a4
  -V fontsize=11pt
  -V geometry:margin=2.4cm
  -V mainfont=NewCM10-Regular.otf
  -V mainfontoptions=BoldFont=NewCM10-Bold.otf,ItalicFont=NewCM10-Italic.otf,BoldItalicFont=NewCM10-BoldItalic.otf
  -V mathfont=NewCMMath-Book.otf
  -V colorlinks=true
  -V linkcolor=black
  -V urlcolor=[HTML]{7B3F00}
  -M "title=$TITLE"
  -M "author=Tom Blackburn"
  -M "date=$VERSION"
)

if [[ "${1:-}" == "--tex" ]]; then
  pandoc "${PANDOC_ARGS[@]}" -o "$OUT/$BASE.tex"
  echo "→ $OUT/$BASE.tex"
else
  pandoc "${PANDOC_ARGS[@]}" --pdf-engine=tectonic -o "$OUT/$BASE.pdf"
  echo "→ $OUT/$BASE.pdf"
fi
