#!/bin/sh
# Compiles Rank16Defs, Cyclotomic16, Rank16Reduction, Rank16Holonomy and Rank16MassGap into .lake/von_koch_scratch/ against the record's
# GluedGenus module in .lake/glued_genus_scratch/ (made by intake/raw/plans_2026-12-12/glued_genus/build.sh), then
# Axioms.lean prints the axioms. Outputs: <module>.out, Axioms.out. Usage (repository root):
# sh intake/raw/plans_2026-12-13/rank16_holonomy/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/rank16_holonomy
O=.lake/von_koch_scratch
LP="$PWD/.lake/glued_genus_scratch:$PWD/$O:\$LEAN_PATH"
for m in Rank16Defs Cyclotomic16 Rank16Reduction Rank16Holonomy Rank16MassGap; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/$m.olean -i $O/$m.ilean $D/$m.lean" > $D/$m.out 2>&1 \
    || { cat $D/$m.out; exit 1; }
  echo "== $m: $(( $(date +%s) - t0 )) s"
done
lake env sh -c "LEAN_PATH=$LP lean $D/Axioms.lean" > $D/Axioms.out 2>&1 || { cat $D/Axioms.out; exit 1; }
cat $D/Rank16Defs.out $D/Cyclotomic16.out $D/Rank16Reduction.out $D/Rank16Holonomy.out $D/Rank16MassGap.out $D/Axioms.out
