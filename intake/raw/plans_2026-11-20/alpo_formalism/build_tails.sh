#!/bin/sh
# Compiles the intake file TailsLandau imports (FamilyDoor, plans_2026-11-20/family_door) into
# .lake/alpo_formalism_scratch/ (gitignored) as module FamilyDoor, then TailsLandau, with `lake env lean` (no `lake build`,
# no seal). FamilyDoor's output goes to alpo_formalism/scratch/tails_FamilyDoor.out, TailsLandau's to
# alpo_formalism/TailsLandau.out. Stops at the first error. Run from the repository root:
#   sh intake/raw/plans_2026-11-20/alpo_formalism/build_tails.sh         (both)
#   sh intake/raw/plans_2026-11-20/alpo_formalism/build_tails.sh tails   (TailsLandau only, FamilyDoor already compiled)
D=intake/raw/plans_2026-11-20
O=.lake/alpo_formalism_scratch
mkdir -p $O
one() {
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D/$1 -o $O/$2.olean -i $O/$2.ilean $D/$1/$2.lean" > "$3" 2>&1
  st=$?
  errs=$(grep -c "error" "$3")
  warns=$(grep -c "warning" "$3")
  echo "== $2: exit $st, $errs error lines, $warns warning lines, $(( $(date +%s) - t0 )) s"
  if [ "$st" != "0" ] || [ "$errs" != "0" ]; then grep -A8 "error" "$3" | head -80; exit 1; fi
}
if [ "$1" != tails ]; then
  one family_door FamilyDoor $D/alpo_formalism/scratch/tails_FamilyDoor.out
fi
one alpo_formalism TailsLandau $D/alpo_formalism/TailsLandau.out
cat $D/alpo_formalism/TailsLandau.out
