#!/bin/sh
# Compiles the two intake files FamilyJoin imports, then FamilyJoin, with `lake env lean` (no `lake build`, no seal):
# FamilyDoor (plans_2026-11-20/family_door) and HeckeTwoTrace (plans_2026-11-20/level_join) go into
# .lake/level_join_scratch/ (gitignored) as modules of those names. The two imports' output goes to
# level_join/scratch/familyjoin_<Module>.out, FamilyJoin's to level_join/FamilyJoin.out. Stops at the first error.
# Run from the repository root:
#   sh intake/raw/plans_2026-11-20/level_join/build.sh          (all three)
#   sh intake/raw/plans_2026-11-20/level_join/build.sh join     (FamilyJoin only, imports already compiled)
D=intake/raw/plans_2026-11-20
O=.lake/level_join_scratch
mkdir -p $O
one() {
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $D/$1 -o $O/$2.olean -i $O/$2.ilean $D/$1/$2.lean" > "$3" 2>&1
  st=$?
  errs=$(grep -c "error" "$3")
  warns=$(grep -c "warning" "$3")
  echo "== $2: exit $st, $errs error lines, $warns warning lines, $(( $(date +%s) - t0 )) s"
  if [ "$st" != "0" ] || [ "$errs" != "0" ]; then grep -A8 "error" "$3" | head -60; exit 1; fi
}
if [ "$1" != join ]; then
  one family_door FamilyDoor $D/level_join/scratch/familyjoin_FamilyDoor.out
  one level_join HeckeTwoTrace $D/level_join/scratch/familyjoin_HeckeTwoTrace.out
fi
one level_join FamilyJoin $D/level_join/FamilyJoin.out
cat $D/level_join/FamilyJoin.out
