#!/bin/sh
# Compiles the number-field chain into .lake/von_koch_scratch/: NFIdealsDefs, NFLcm, NFConv, NFZeta, NFDoor, NFVonKoch
# (NFDoor needs the record's Mellin nodes there: `lake env /usr/bin/python3 -I intake/raw/plans_2026-12-12/von_koch/build_par.py
# 4 Theorems/Thm_RH_Collab_Mellin_{differentiableOn_mellinCont,LSeries_eq_mellinCont,eventually_eq_zero_of_deriv_eq_mul,
# differentiable_zetaSing,zetaSing_of_ne}.lean`), then NFAxioms.lean prints the axioms. Outputs: <module>.out, NFAxioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-12/von_koch/build_nf.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-12/von_koch
O=.lake/von_koch_scratch
LP="$PWD/$O:\$LEAN_PATH"
for m in NFIdealsDefs NFLcm NFConv NFZeta NFDoor NFVonKoch; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/$m.olean -i $O/$m.ilean $D/$m.lean" > $D/$m.out 2>&1 \
    || { cat $D/$m.out; exit 1; }
  echo "== $m: $(( $(date +%s) - t0 )) s"
done
lake env sh -c "LEAN_PATH=$LP lean $D/NFAxioms.lean" > $D/NFAxioms.out 2>&1 || { cat $D/NFAxioms.out; exit 1; }
cat $D/NFIdealsDefs.out $D/NFLcm.out $D/NFConv.out $D/NFZeta.out $D/NFDoor.out $D/NFVonKoch.out $D/NFAxioms.out
