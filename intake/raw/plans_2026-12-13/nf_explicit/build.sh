#!/bin/sh
# Compiles NFExplicit.lean (module NFExplicit) and NFGolden.lean into .lake/von_koch_scratch/ against NFVonKoch (made there by
# intake/raw/plans_2026-12-12/von_koch/build_nf.sh) and the record's GoldenResidue (build_par.py), then Axioms.lean prints the
# axioms. Output: NFExplicit.out, NFGolden.out, Axioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/nf_explicit/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/nf_explicit
O=.lake/von_koch_scratch
LP="$PWD/$O:\$LEAN_PATH"
lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/NFExplicit.olean -i $O/NFExplicit.ilean $D/NFExplicit.lean" > $D/NFExplicit.out 2>&1 \
  || { cat $D/NFExplicit.out; exit 1; }
lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/NFGolden.olean -i $O/NFGolden.ilean $D/NFGolden.lean" > $D/NFGolden.out 2>&1 \
  || { cat $D/NFGolden.out; exit 1; }
lake env sh -c "LEAN_PATH=$LP lean $D/Axioms.lean" > $D/Axioms.out 2>&1 || { cat $D/Axioms.out; exit 1; }
cat $D/NFExplicit.out $D/NFGolden.out $D/Axioms.out
