#!/bin/sh
# Compiles PoleArgument.lean (Mathlib only) as a module into .lake/twin_gold_fqt_scratch/, then elaborates it and
# UnifiedPole.lean with `#print axioms` appended. Output: PoleArgument.out, UnifiedPole.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/twin_gold_fqt/build.sh
set -e
cd "$(dirname "$0")/../../../.."
F=intake/raw/plans_2026-12-13/twin_gold_fqt
O=.lake/twin_gold_fqt_scratch
mkdir -p $O
lake env lean --root=$F -o $O/PoleArgument.olean -i $O/PoleArgument.ilean $F/PoleArgument.lean
{ cat $F/PoleArgument.lean; for n in annihilate pole_argument pole_argument_bound; do echo "#print axioms RH.TwinGoldFqt.$n"; done; } > $O/PoleArgumentAxioms.lean
lake env lean $O/PoleArgumentAxioms.lean > $F/PoleArgument.out 2>&1
{ cat $F/UnifiedPole.lean; for n in dictionary pole_argument_exponent exists_exp_injective ofReal_mul_exp_cpow windowed_pole one_sided_fails; do echo "#print axioms RH.TwinGoldFqt.$n"; done; } > $O/UnifiedPoleAxioms.lean
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $O/UnifiedPoleAxioms.lean" > $F/UnifiedPole.out 2>&1
cat $F/PoleArgument.out $F/UnifiedPole.out
