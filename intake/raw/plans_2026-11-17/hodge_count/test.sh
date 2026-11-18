#!/bin/sh
# Compiles a file of this folder at the pin, saving Lean's output beside it as <file>.out. `GhostHalf` imports `Door1`
# from .lake/intake_build/ (built by `/usr/bin/python3 scripts/intake_graph.py build`) and sealed statements.
# Usage (repository root): sh intake/raw/plans_2026-11-17/hodge_count/test.sh GhostHalf
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-17/hodge_count
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
