#!/bin/sh
# Build the blueprint: regenerate roots, extract nodes from Lean (LeanArchitect), compile the web version
# (leanblueprint → plasTeX, which needs a TeX distribution for kpsewhich), check every \lean declaration (checkdecls).
set -e; cd "$(dirname "$0")/.."
export PATH="$HOME/.local/share/uv/tools/leanblueprint/bin:$HOME/.local/bin:/Library/TeX/texbin:$PATH"
command -v kpsewhich >/dev/null || { echo "kpsewhich not found: install a TeX distribution (BasicTeX)" >&2; exit 1; }
sh scripts/mk_roots.sh
lake build P2M Definitions Theorems Solutions
lake build Definitions:blueprint Theorems:blueprint
leanblueprint web
leanblueprint checkdecls
echo "blueprint: web built at blueprint/web, declarations checked"
