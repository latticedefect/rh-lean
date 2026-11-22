#!/bin/sh
# Compiles ErgoTemp.lean into .lake/hecke_touch_scratch/ (module ErgoTemp; needs HeckeTouch and ErgoBand there, from build.sh),
# then elaborates CodesLight.lean against it, the lake build (Theorems.Thm_RH_EsTower_ihara_root_on_circle,
# Vendor.Whole.Nov18.TwoSheets) and .lake/intake_build/. Output: CodesLight.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_codes.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/HeckeTouch.olean ] && [ -f $B/ErgoBand.olean ] || sh $H/build.sh > /dev/null
t0=$(date +%s)
if [ ! -f $B/ErgoTemp.olean ] || [ $H/ErgoTemp.lean -nt $B/ErgoTemp.olean ]; then
  lake env sh -c "LEAN_PATH=$P lean --root=$H -o $B/ErgoTemp.olean -i $B/ErgoTemp.ilean $H/ErgoTemp.lean" > /dev/null 2>&1
  echo "== ErgoTemp olean: exit $?"
fi
lake env sh -c "LEAN_PATH=$P lean $H/CodesLight.lean" > $H/CodesLight.out 2>&1
echo "== CodesLight: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/CodesLight.out
