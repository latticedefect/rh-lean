#!/bin/sh
# Compiles a file of this folder at the pin, saving Lean's output beside it as <file>.out. LEAN_PATH adds:
#   .lake/intake_build      the intake modules (DedekindGaussian), built by `/usr/bin/python3 scripts/intake_graph.py build`;
#   .lake/intake_build_wck  this folder's module ChiZeroFamily, built by `build.sh`;
#   .lake/unit11/w2/build   the thesis modules RiemannHypothesis.* and RHWindow.* at the pin (the unit-11 Gate-A layout of
#                           intake/raw/thesis_rh/lean_rh_final and intake/raw/plans_2026-10-30/window_doors, compiled by
#                           .lake/unit11/w2/compile.sh), whose declarations are public there.
# Usage (repository root): sh intake/raw/plans_2026-11-12/weil_criterion_k/test.sh WeilCriterionK
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/weil_criterion_k
P=$PWD/.lake/intake_build:$PWD/.lake/intake_build_wck:$PWD/.lake/unit11/w2/build
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$P lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
