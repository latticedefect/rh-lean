#!/bin/sh
# Compiles the record's GeometricClock.lean (plans_2026-11-21/geometric_clock/, Mathlib only) into
# .lake/geometric_clock_scratch/GeometricClock.olean when missing or stale, then elaborates FrontWave.lean against it with
# `#print axioms` appended. Output: FrontWave.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_front.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
G=intake/raw/plans_2026-11-21/geometric_clock
B=.lake/geometric_clock_scratch
mkdir -p $B
t0=$(date +%s)
if [ ! -f $B/GeometricClock.olean ] || [ $G/GeometricClock.lean -nt $B/GeometricClock.olean ]; then
  lake env lean --root=$G -o $B/GeometricClock.olean -i $B/GeometricClock.ilean $G/GeometricClock.lean > /dev/null 2>&1
  echo "== GeometricClock olean: exit $?"
fi
{ cat $H/FrontWave.lean; for n in sum_by_parts sum_by_parts_twice norm_sum_le_twice vp_eq_average_sharp dm_second_diff_le vp_doubling vp_tendsto page_front_wave level_front_wave; do echo "#print axioms RH.FrontWave.$n"; done; } > $B/FrontWaveAxioms.lean
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean $B/FrontWaveAxioms.lean" > $H/FrontWave.out 2>&1
echo "== FrontWave: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/FrontWave.out
