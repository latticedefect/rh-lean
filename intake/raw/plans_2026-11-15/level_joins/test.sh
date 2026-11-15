#!/bin/sh
# Compiles a file of this folder at the pin, saving Lean's output beside it as <file>.out. `LevelJoins` imports sealed statements, `LevinsonStep` and `GrassmannLoops`
# from .lake/intake_build/ (built by `/usr/bin/python3 scripts/intake_graph.py build`).
# Usage (repository root): sh intake/raw/plans_2026-11-15/level_joins/test.sh LevelJoins
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-15/level_joins
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
