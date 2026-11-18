#!/bin/sh
# Compiles a file of this folder at the pin as a module into .lake/intake_build/ (the folder scripts/intake_graph.py
# builds into, with its command), saving Lean's output beside the file as <file>.out.
# `GhostHalf` imports `Door1` from .lake/intake_build/ (built by `/usr/bin/python3 scripts/intake_graph.py build`) and
# sealed statements; `FarGhost` imports `GhostHalf` and `Vendor/Whole/Nov17/` (built by `lake build Vendor`).
# Usage (repository root), in this order:
#   sh intake/raw/plans_2026-11-17/hodge_count/test.sh GhostHalf
#   sh intake/raw/plans_2026-11-17/hodge_count/test.sh FarGhost
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-17/hodge_count
B=$PWD/.lake/intake_build
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$B lean --root=$D -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
