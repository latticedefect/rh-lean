#!/bin/sh
# Compiles a file of this folder at the pin against the intake modules in .lake/intake_build/ (built by
# `/usr/bin/python3 scripts/intake_graph.py build`) and the Yang–Mills cluster in .lake/intake_ym/ (built by
# plans_2026-11-11/ym_positivity/build_ym_cluster.sh), saving Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-13/levinson_step/test.sh LevinsonStep
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-13/levinson_step
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/.lake/intake_ym lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
