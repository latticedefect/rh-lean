#!/bin/sh
# Compiles a file of this folder at the pin, saving Lean's output beside it as <file>.out. LEAN_PATH adds:
#   .lake/intake_build      the intake modules (DedekindGaussian), built by `/usr/bin/python3 scripts/intake_graph.py build`;
#   .lake/intake_build_wck  this folder's module ChiZeroFamily, built by `build.sh`;
#   .lake/intake_thesis     the thesis modules RiemannHypothesis.* and RHWindow.* at the pin (the unit-11 Gate-A layout,
#                           committed as intake/raw/plans_2026-11-12/thesis_unit11_layout/, compiled by its build.sh), whose declarations are public there.
# Usage (repository root): sh intake/raw/plans_2026-11-12/weil_criterion_k/test.sh WeilCriterionK
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/weil_criterion_k
P=$PWD/.lake/intake_build:$PWD/.lake/intake_build_wck:$PWD/.lake/intake_thesis
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$P lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
