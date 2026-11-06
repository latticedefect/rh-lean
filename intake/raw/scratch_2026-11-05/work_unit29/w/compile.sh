#!/bin/sh
# unit 29: compile the laid-out modules at the pin (rh-lean's built modules on the path), oleans to /Users/tomblackburn/Developer/rh-lean/work_unit29/w/build. From the repo root.
W=/Users/tomblackburn/Developer/rh-lean/work_unit29/w
LEAN=$(lake env which lean); BASE=$(lake env printenv LEAN_PATH)
for m in ${@:-$(cat $W/order.txt)}; do
  p=$(echo $m | tr . /); mkdir -p $W/build/$(dirname $p)
  /usr/bin/time -p env LEAN_PATH="$W/build:$BASE" $LEAN -DautoImplicit=false -R $W/src -o $W/build/$p.olean -i $W/build/$p.ilean $W/src/$p.lean > $W/log/$m.txt 2>&1
  echo "$m exit $? errors $(grep -c 'error:' $W/log/$m.txt) warnings $(grep -c 'warning:' $W/log/$m.txt)"
done
