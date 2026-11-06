#!/bin/sh
# sphere_packing_mathinc port: compile modules at the pin; oleans to work_spl_mi/build. From the repo root.
R=/Users/tomblackburn/Developer/rh-lean
W=$R/work_spl_mi; SRC=$R/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port
LEAN=$(lake env which lean); BASE=$(lake env printenv LEAN_PATH)
for m in "$@"; do
  p=$(echo $m | tr . /); mkdir -p $W/build/$(dirname $p)
  /usr/bin/time -p env LEAN_PATH="$W/build:$BASE" $LEAN -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -R $SRC -o $W/build/$p.olean -i $W/build/$p.ilean $SRC/$p.lean > $W/log/$m.txt 2>&1
  echo "$m exit $? errors $(grep -c 'error:' $W/log/$m.txt) warnings $(grep -c 'warning:' $W/log/$m.txt) $(grep real $W/log/$m.txt)"
done
