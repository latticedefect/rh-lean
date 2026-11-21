#!/bin/sh
# Elaborates ExponentEveryLevel.lean with `#print axioms` appended (no seal), against FLTRamanujanLevels and its inputs
# compiled in .lake/intake_build_fltram/, .lake/intake_build_bram/, .lake/intake_build_ymnewer/ (plans_2026-11-19/flt_ramanujan:
# build_inputs.sh, test.sh, test_inputs.sh) and ExponentLadder in .lake/closed_polynomial_scratch/ (build_deficit.sh).
# Output: ExponentEveryLevel.out. Usage (repository root): sh intake/raw/plans_2026-11-21/closed_polynomial/build_every_level.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/closed_polynomial
O=.lake/closed_polynomial_scratch
{ cat $D/ExponentEveryLevel.lean; for n in pw_eq_dk dk_cos rung_angle dk_sq_le rung_of_ramanujan rung_every_level; do echo "#print axioms RH.ExponentEveryLevel.$n"; done; } > $O/ExponentEveryLevelAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/intake_build_fltram:$PWD/.lake/intake_build_bram:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer:$PWD/$O lean -M 30000 $O/ExponentEveryLevelAxioms.lean" > $D/ExponentEveryLevel.out 2>&1
echo "== ExponentEveryLevel: exit $?, $(grep -c 'error' $D/ExponentEveryLevel.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ExponentEveryLevel.out
