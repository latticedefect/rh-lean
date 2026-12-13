#!/bin/sh
# Compiles FFVonKoch.lean into .lake/von_koch_scratch/ (module FFVonKoch) against the record's Stepanov theorem
# RH.Thesis.RHCurves.riemann_hypothesis_hec. As in build.sh, the record modules in that statement's import closure
# (closure.py) are compiled there first when missing; a Theorems/ file from a copy without `import Architect` and its
# `blueprint` attribute. Then FFAxioms.lean prints the axioms of every theorem. Output: FFVonKoch.out, FFAxioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-12/von_koch/build_ff.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-12/von_koch
O=.lake/von_koch_scratch
mkdir -p $O/src
LP="$PWD/$O:\$LEAN_PATH"
for f in $(/usr/bin/python3 -I $D/closure.py Theorems/Thm_RH_Thesis_RHCurves_riemann_hypothesis_hec.lean); do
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
lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/FFVonKoch.olean -i $O/FFVonKoch.ilean $D/FFVonKoch.lean" > $D/FFVonKoch.out 2>&1 \
  || { cat $D/FFVonKoch.out; exit 1; }
echo "== FFVonKoch: $(( $(date +%s) - t0 )) s"
lake env sh -c "LEAN_PATH=$LP lean $D/FFAxioms.lean" > $D/FFAxioms.out 2>&1 || { cat $D/FFAxioms.out; exit 1; }
cat $D/FFVonKoch.out $D/FFAxioms.out
