#!/bin/sh
# Compiles a file of this folder at the pin, as a module in .lake/intake_build/ (gitignored; the folder that
# scripts/intake_graph.py builds into), so that a file of this folder can import another by its stem.
# Build order: LocalisedLimit, ZeroSidePolar (no intake imports), then KernelCut (imports both), then KernelLimit
# (imports KernelCut), then KernelTail (imports KernelLimit), then Mollify (imports
# KernelTail), then MollifiedCut (imports Mollify), then CutOverlap
# (imports MollifiedCut).
# RealAxisDoor imports no intake file.
# Usage (repository root): sh intake/raw/plans_2026-11-17/real_axis_door/test.sh <Module>   (saves <Module>.out)
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-17/real_axis_door
B=.lake/intake_build
mkdir -p $B
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$B lean -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
