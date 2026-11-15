#!/bin/sh
# Compiles one file of this folder at the pin with `lake env lean` (no `lake build`), saving Lean's output beside it as
# <file>.out and the module into .lake/intake_build_ympencil/ (gitignored), so that a later file of the folder can import
# it by its stem. Only the three Mathlib-only files compile here: WilsonPencil, TraceDoubling, TraceConcentration
# (TraceConcentration imports TraceDoubling, so compile TraceDoubling first). KreinPencil and ReplicaArea import the
# ym_gap library (YMGap.BlockContraction, YMGap.SmearedVectors), which is not in this repository.
# Usage (repository root): sh intake/raw/plans_2026-11-15/ym_krein_pencil/test.sh <Module>
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-15/ym_krein_pencil
B=.lake/intake_build_ympencil
mkdir -p $B
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$B lean -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
