#!/bin/sh
# Compiles the intake files ChebyshevAverage and FamilyW3 import, then the two files, with `lake env lean` (no
# `lake build`, no seal). Modules go to .lake/alpo_formalism_scratch/ (gitignored): GzbarQuadrature (alpo_formalism),
# FamilyDoor (family_door), TailsLandau (alpo_formalism), ChebyshevAverage, FamilyW3. The imports' output goes to
# alpo_formalism/scratch/cheb_<Module>.out, the two files' to alpo_formalism/ChebyshevAverage.out and FamilyW3.out.
# Stops at the first error. Run from the repository root:
#   sh intake/raw/plans_2026-11-20/alpo_formalism/build_cheb.sh          (everything)
#   sh intake/raw/plans_2026-11-20/alpo_formalism/build_cheb.sh cheb     (ChebyshevAverage and FamilyW3, imports compiled)
#   sh intake/raw/plans_2026-11-20/alpo_formalism/build_cheb.sh fam      (FamilyW3 only)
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
if [ "$1" != cheb ] && [ "$1" != fam ]; then
  one alpo_formalism GzbarQuadrature $D/alpo_formalism/scratch/cheb_GzbarQuadrature.out
  one family_door FamilyDoor $D/alpo_formalism/scratch/cheb_FamilyDoor.out
  one alpo_formalism TailsLandau $D/alpo_formalism/scratch/cheb_TailsLandau.out
fi
if [ "$1" != fam ]; then
  one alpo_formalism ChebyshevAverage $D/alpo_formalism/ChebyshevAverage.out
fi
one alpo_formalism FamilyW3 $D/alpo_formalism/FamilyW3.out
cat $D/alpo_formalism/ChebyshevAverage.out $D/alpo_formalism/FamilyW3.out
