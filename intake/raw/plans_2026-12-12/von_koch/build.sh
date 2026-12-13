#!/bin/sh
# Compiles VonKoch.lean into .lake/von_koch_scratch/ (module VonKoch) against the record's sharp one-sided door
# RH.OneSided.riemannHypothesis_of_oneSided_sharp. The lake build of this checkout is absent, so the record modules in that
# statement's import closure (closure.py) are compiled there first, under their own module names, when missing. A Theorems/
# file is compiled from a copy without `import Architect` and its `blueprint` attribute (Architect is not built here).
# Then Axioms.lean prints the axioms of every door and lemma. Output: VonKoch.out, Axioms.out. Usage (repository root): sh intake/raw/plans_2026-12-12/von_koch/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-12/von_koch
O=.lake/von_koch_scratch
mkdir -p $O/src
LP="$PWD/$O:\$LEAN_PATH"
for f in $(/usr/bin/python3 -I $D/closure.py Theorems/Thm_RH_OneSided_riemannHypothesis_of_oneSided_sharp.lean); do
  m=${f%.lean}
  [ -f $O/$m.olean ] && continue
  mkdir -p $O/$(dirname $m)
  root=.
  src=$f
  case $f in
    Theorems/*)
      mkdir -p $O/src/$(dirname $f)
      sed -e '/^import Architect$/d' -e 's/@\[blueprint "[^"]*"\] *//' -e 's/@\[blueprint "[^"]*", */@[/' $f > $O/src/$f
      root=$O/src
      src=$O/src/$f
      ;;
  esac
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$LP lean --root=$root -o $O/$m.olean -i $O/$m.ilean $src" > $O/$(basename $m).log 2>&1 \
    || { cat $O/$(basename $m).log; exit 1; }
  echo "== $m: $(( $(date +%s) - t0 )) s"
done
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/VonKoch.olean -i $O/VonKoch.ilean $D/VonKoch.lean" > $D/VonKoch.out 2>&1 \
  || { cat $D/VonKoch.out; exit 1; }
echo "== VonKoch: $(( $(date +%s) - t0 )) s"
lake env sh -c "LEAN_PATH=$LP lean $D/Axioms.lean" > $D/Axioms.out 2>&1 || { cat $D/Axioms.out; exit 1; }
cat $D/VonKoch.out $D/Axioms.out
