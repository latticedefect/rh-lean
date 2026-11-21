#!/bin/sh
# Compiles GeometricClock.lean into .lake/geometric_clock_scratch/ (module `GeometricClock`), then elaborates DeepEveryLevel.lean
# with `#print axioms` appended against it and FLTRamanujanLevels with its inputs (.lake/intake_build_fltram/,
# .lake/intake_build_bram/, .lake/intake_build_ymnewer/, built by plans_2026-11-19/flt_ramanujan). Output: DeepEveryLevel.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/geometric_clock/build_every_level.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/geometric_clock
O=.lake/geometric_clock_scratch
mkdir -p $O
lake env lean -o $O/GeometricClock.olean -i $O/GeometricClock.ilean $D/GeometricClock.lean > /dev/null
{ cat $D/DeepEveryLevel.lean; echo "#print axioms RH.DeepEveryLevel.deepRH_every_level"; } > $O/DeepEveryLevelAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/.lake/intake_build_fltram:$PWD/.lake/intake_build_bram:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer:$PWD/$O lean -M 30000 $O/DeepEveryLevelAxioms.lean" > $D/DeepEveryLevel.out 2>&1 || true
echo "== DeepEveryLevel: $(grep -c 'error' $D/DeepEveryLevel.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/DeepEveryLevel.out
