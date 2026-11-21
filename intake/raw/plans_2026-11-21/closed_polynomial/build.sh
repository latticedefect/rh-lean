#!/bin/sh
# Compiles HeckeTwoTrace (plans_2026-11-20/level_join) into .lake/closed_polynomial_scratch/ (gitignored) as a module,
# then ClosedPolynomial.lean with `lake env lean` (no `lake build`, no seal). Output: ClosedPolynomial.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/closed_polynomial/build.sh [deps]
#   `deps` (or a missing olean) recompiles HeckeTwoTrace first.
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
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $D/ClosedPolynomial.lean" > $D/ClosedPolynomial.out 2>&1
echo "== ClosedPolynomial: exit $?, $(grep -c 'error' $D/ClosedPolynomial.out) error lines, $(grep -c 'declaration uses' $D/ClosedPolynomial.out) sorry nodes, $(( $(date +%s) - t0 )) s"
cat $D/ClosedPolynomial.out
