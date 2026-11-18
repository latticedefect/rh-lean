#!/bin/sh
# Compiles one file of this folder at the pin with `lake env lean` (no `lake build`), saving Lean's output beside it as
# <file>.out and the module into .lake/intake_build_h4fold/ (gitignored), so that a later file of the folder can import
# it by its name. `E8Block` is imported from .lake/intake_build_ymnewer/ (plans_2026-11-17/ym_gap_newer/test.sh).
# Build order: H4Fold H4FoldClock. Lean is capped at 16 GB (`-M 16000`): a runaway proof stops with an error.
# Usage (repository root): sh intake/raw/plans_2026-11-18/h4_fold/test.sh <Module>
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-18/h4_fold
B=.lake/intake_build_h4fold
mkdir -p $B
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean -M 16000 --root=$D -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
