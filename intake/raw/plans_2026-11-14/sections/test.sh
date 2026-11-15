#!/bin/sh
# Compiles a file of this folder at the pin against the sealed statements (`lake build` first), saving Lean's output
# beside it as <file>.out. `Sections` imports Mathlib and sealed modules only; `SectionsGrassmann` imports `Sections` from
# .lake/intake_build/ (built by `/usr/bin/python3 scripts/intake_graph.py build`).
# Usage (repository root): sh intake/raw/plans_2026-11-14/sections/test.sh Sections
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-14/sections
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
