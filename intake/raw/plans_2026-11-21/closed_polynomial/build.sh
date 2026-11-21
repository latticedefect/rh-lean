#!/bin/sh
# Compiles HeckeTwoTrace (plans_2026-11-20/level_join) into .lake/closed_polynomial_scratch/ (gitignored) as a module,
# then ClosedPolynomial.lean (as a module there too) and ClosedCerts.lean (the 58 levels) with `lake env lean`
# (no `lake build`, no seal). Output: ClosedPolynomial.out, ClosedCerts.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/closed_polynomial/build.sh [deps]
#   `deps` (or a missing olean) recompiles HeckeTwoTrace first.
# To regenerate the Lean from the PARI data and the certificates (repository root):
#   /usr/bin/python3 $D/scratch/fill_template.py
#   /usr/bin/python3 $D/scratch/gen_closed_certs.py Definitions/Def_RH_Tower_FillM8.lean $D/ClosedCerts.lean
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/closed_polynomial
S=intake/raw/plans_2026-11-20/level_join
O=.lake/closed_polynomial_scratch
mkdir -p $O
if [ "$1" = deps ] || [ ! -f $O/HeckeTwoTrace.olean ]; then
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $S -o $O/HeckeTwoTrace.olean -i $O/HeckeTwoTrace.ilean $S/HeckeTwoTrace.lean" > $D/scratch/dep_HeckeTwoTrace.out 2>&1
  echo "== HeckeTwoTrace: exit $?, $(( $(date +%s) - t0 )) s"
fi
for M in ClosedPolynomial ClosedCerts; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D -o $O/$M.olean -i $O/$M.ilean $D/$M.lean" > $D/$M.out 2>&1
  echo "== $M: exit $?, $(grep -c 'error' $D/$M.out) error lines, $(grep -c 'declaration uses' $D/$M.out) sorry nodes, $(( $(date +%s) - t0 )) s"
  cat $D/$M.out
done
