#!/bin/sh
# After build.py: compiles Compare.lean and CompareKerr.lean into .lake/alpoge_scratch/ (with KerrOfRH from
# plans_2026-11-20/kerr_of_rh, and ERHDoors from .lake/openai_erh_scratch/, which openai_erh/build.sh makes), then prints
# the axioms of every Alpoge.*.Statement and of the comparison theorems into Axioms.out.
# The built tree comes before .lake/openai_erh_scratch on the search path, so its partial Solutions/ does not shadow it.
# The 41 statements are in the tree (Vendor/Whole/Dec13/AlpogeStatements/, built by lake); Compare.lean and CompareKerr.lean
# stay here until the OAI port is in the tree. Output: Axioms_scratch.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/alpoge_statements/axioms.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/alpoge_statements
O=.lake/alpoge_scratch
LP="$PWD/$O:\$LEAN_PATH:$PWD/.lake/openai_erh_scratch"
lake env sh -c "LEAN_PATH=$LP lean --root=intake/raw/plans_2026-11-20/kerr_of_rh -o $O/KerrOfRH.olean -i $O/KerrOfRH.ilean intake/raw/plans_2026-11-20/kerr_of_rh/KerrOfRH.lean" > /dev/null
lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/Compare.olean -i $O/Compare.ilean $D/Compare.lean" > $D/Compare.out 2>&1
lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/CompareKerr.olean -i $O/CompareKerr.ilean $D/CompareKerr.lean" > $D/CompareKerr.out 2>&1
{
  for f in Vendor/Whole/Dec13/AlpogeStatements/*.lean; do echo "import Vendor.Whole.Dec13.AlpogeStatements.$(basename $f .lean)"; done
  echo "import CompareKerr"
  for f in Vendor/Whole/Dec13/AlpogeStatements/*.lean; do echo "#print axioms Alpoge.$(basename $f .lean).Statement"; done
  for n in criticalLine_of_alpoge riemannHypothesis_of_alpoge eq_of_eq_on_re_gt_one noZeroRightOfOne_of_alpoge \
    alpoge_of_criticalLine alpoge_iff kerrPicture_of_alpoge; do
    echo "#print axioms RH.AlpogeStatements.$n"
  done
} > $O/AxiomsAll.lean
lake env sh -c "LEAN_PATH=$LP lean $O/AxiomsAll.lean" > $D/Axioms_scratch.out 2>&1
cat $D/Axioms_scratch.out
