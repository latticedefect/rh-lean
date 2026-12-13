#!/bin/sh
# Compiles ShtukaRungs.lean (the fold rungs on the record's shtuka) with `lake env lean`, against
# - plans_2026-12-12/glued_genus (.lake/glued_genus_scratch/, built by that folder's build.sh): GluedGenus, GenusHalfStep,
#   E8Holonomy, Ladder, HeckeTouch, KerrOrbits; its SSGenus.lean and MyersPerry.lean, which that script runs without
#   writing an .olean, are compiled here as modules into .lake/shtuka_rungs_scratch/ when missing;
# - plans_2026-11-19/flt_ramanujan and plans_2026-11-16/brandt_ramanujan (.lake/intake_build_fltram/, intake_build_bram/)
#   and plans_2026-11-17/ym_gap_newer (.lake/intake_build_ymnewer/), as glued_genus's SSGenus uses them;
# - plans_2026-12-12/openai_erh (.lake/openai_erh_scratch/, built by that folder's build.sh): DoublingChain,
#   ConstructionE8, FrobTorus, Isometry32 (with Rung32, Split32), ERHDefs. Its scratch carries `Vendor/` and
#   `Definitions/` folders, so it goes last on LEAN_PATH, after the lake path, or it hides the FLT tree.
# Output: ShtukaRungs.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/shtuka_rungs/build.sh
set -e
echo "superseded: ShtukaRungs and ShtukaFamily are in the tree (NOTES.md, In the tree); no scratch builds (CLAUDE.md)" >&2; exit 1
cd "$(dirname "$0")/../../../.."
R=$PWD
D=intake/raw/plans_2026-12-13/shtuka_rungs
G=intake/raw/plans_2026-12-12/glued_genus
O=.lake/shtuka_rungs_scratch
mkdir -p $O
for f in .lake/glued_genus_scratch/E8Holonomy.olean .lake/glued_genus_scratch/HeckeTouch.olean \
    .lake/intake_build_fltram/FLTRamanujanLevels.olean .lake/openai_erh_scratch/Isometry32.olean \
    .lake/openai_erh_scratch/ERHDefs.olean; do
  [ -f $f ] || { echo "missing $f: run the glued_genus and openai_erh build scripts first"; exit 1; }
done
if [ ! -f $O/SSGenus.olean ]; then
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$R/.lake/glued_genus_scratch:$R/.lake/intake_build_fltram:$R/.lake/intake_build_bram:\$LEAN_PATH:$R/.lake/intake_build_ymnewer lean -M 30000 --root=$G -o $O/SSGenus.olean -i $O/SSGenus.ilean $G/SSGenus.lean" > $O/SSGenus.log 2>&1 || { cat $O/SSGenus.log; exit 1; }
  echo "== SSGenus: $(( $(date +%s) - t0 )) s"
fi
if [ ! -f $O/MyersPerry.olean ]; then
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$R/.lake/glued_genus_scratch:$R/.lake/intake_build_ymnewer:\$LEAN_PATH lean --root=$G -o $O/MyersPerry.olean -i $O/MyersPerry.ilean $G/MyersPerry.lean" > $O/MyersPerry.log 2>&1 || { cat $O/MyersPerry.log; exit 1; }
  echo "== MyersPerry: $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$R/$O:$R/.lake/glued_genus_scratch:$R/.lake/intake_build_fltram:$R/.lake/intake_build_bram:\$LEAN_PATH:$R/.lake/intake_build_ymnewer:$R/.lake/openai_erh_scratch/oai:$R/.lake/openai_erh_scratch lean -M 30000 $D/ShtukaRungs.lean" > $D/ShtukaRungs.out 2>&1 || { cat $D/ShtukaRungs.out; exit 1; }
echo "== ShtukaRungs: $(( $(date +%s) - t0 )) s"
cat $D/ShtukaRungs.out
