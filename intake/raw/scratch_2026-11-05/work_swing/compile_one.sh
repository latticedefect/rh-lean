#!/bin/sh
# usage (from the repo root): sh work_swing/compile_one.sh RiemannHypothesis.Xi
m=$1; p=$(echo $m | tr . /); W=$(pwd)/work_swing
LEAN=$(lake env which lean); BASE=$(lake env printenv LEAN_PATH)
LEAN_PATH="$W/build:$BASE" $LEAN -R $W/src -o $W/build/$p.olean $W/src/$p.lean
