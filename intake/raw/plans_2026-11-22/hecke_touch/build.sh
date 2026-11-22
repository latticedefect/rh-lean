#!/bin/sh
# Compiles HeckeTouch.lean into .lake/hecke_touch_scratch/ (module HeckeTouch) against .lake/intake_build/ (LatticeClasses,
# TowerDoors, as scripts/intake_graph.py compiles them) and the lake build (Vendor.Whole.Nov16.TouchStep), then elaborates
# TowerTouch.lean, compiles ErgoBand.lean and elaborates E8Touch.lean. Outputs: HeckeTouch.out, TowerTouch.out, ErgoBand.out,
# E8Touch.out, RungsTouch.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
mkdir -p $B
P="$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean --root=$H -o $B/HeckeTouch.olean -i $B/HeckeTouch.ilean $H/HeckeTouch.lean" > $H/HeckeTouch.out 2>&1
echo "== HeckeTouch: exit $?, $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean $H/TowerTouch.lean" > $H/TowerTouch.out 2>&1
lake env sh -c "LEAN_PATH=$P lean --root=$H -o $B/ErgoBand.olean -i $B/ErgoBand.ilean $H/ErgoBand.lean" > $H/ErgoBand.out 2>&1
lake env sh -c "LEAN_PATH=$P lean $H/E8Touch.lean" > $H/E8Touch.out 2>&1
lake env sh -c "LEAN_PATH=$P lean $H/RungsTouch.lean" > $H/RungsTouch.out 2>&1
lake env sh -c "LEAN_PATH=$P lean $H/ErgoTemp.lean" > $H/ErgoTemp.out 2>&1
echo "== TowerTouch: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/HeckeTouch.out $H/TowerTouch.out $H/ErgoBand.out $H/E8Touch.out $H/RungsTouch.out $H/ErgoTemp.out
