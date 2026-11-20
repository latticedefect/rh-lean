#!/bin/sh
# Compiles the intake modules this folder imports, then FamilyUpper, with `lake env lean` (no `lake build`, no seal):
# UpperLandau (plans_2026-11-20/real_zeros) and FamilyDoor (plans_2026-11-20/family_door) go into
# .lake/intake_build_nov20/ (gitignored) as modules of those names, so FamilyUpper can import them.
# Usage (repository root): sh intake/raw/plans_2026-11-20/family_upper/test.sh [deps]
#   with `deps` it rebuilds the two imported modules first.
set -e
cd "$(dirname "$0")/../../../.."
B=.lake/intake_build_nov20
D=intake/raw/plans_2026-11-20
mkdir -p $B
one() { lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$D/$1 -o $B/$2.olean -i $B/$2.ilean $D/$1/$2.lean"; }
if [ "$1" = deps ] || [ ! -f $B/UpperLandau.olean ] || [ ! -f $B/FamilyDoor.olean ]; then
  one real_zeros UpperLandau
  one family_door FamilyDoor
fi
one family_upper FamilyUpper > $D/family_upper/FamilyUpper.out 2>&1 || { cat $D/family_upper/FamilyUpper.out; exit 1; }
cat $D/family_upper/FamilyUpper.out
