#!/bin/sh
# Compiles the intake LatchClose (level_join) into .lake/level_join_scratch/ (gitignored) as module LatchClose, then
# FirstRung against it, with `lake env lean` (no `lake build`, no seal). LatchClose's output goes to
# level_join/scratch/firstrung_LatchClose.out, FirstRung's to level_join/FirstRung.out. Stops at the first error.
# Run from the repository root:
#   sh intake/raw/plans_2026-11-20/level_join/scratch/firstrung_build.sh        (both)
#   sh intake/raw/plans_2026-11-20/level_join/scratch/firstrung_build.sh rung   (FirstRung only, LatchClose compiled)
D=intake/raw/plans_2026-11-20/level_join
O=.lake/level_join_scratch
mkdir -p $O
one() {
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D -o $O/$1.olean -i $O/$1.ilean $D/$1.lean" > "$2" 2>&1
  st=$?
  errs=$(grep -c "error" "$2")
  warns=$(grep -c "warning" "$2")
  echo "== $1: exit $st, $errs error lines, $warns warning lines, $(( $(date +%s) - t0 )) s"
  if [ "$st" != "0" ] || [ "$errs" != "0" ]; then grep -A8 "error" "$2" | head -80; exit 1; fi
}
if [ "$1" != rung ]; then
  one LatchClose $D/scratch/firstrung_LatchClose.out
fi
one FirstRung $D/FirstRung.out
cat $D/FirstRung.out
