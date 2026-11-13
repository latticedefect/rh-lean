#!/bin/sh
# Compiles, one module at a time in dependency order (sp_order.txt), the 50 SpherePacking modules this folder imports, from the
# pin port intake/raw/plans_2026-11-02/sphere_packing_mathinc/port (read, not edited), with that port's options (its
# PORT_LOG.md), into .lake/intake_build_p2/.
# One fix, applied only where the port's file fails on it: the port changed every `open ModularForm` to
# `open ModularForm hiding E₄ E₆`, which fails (`Unknown constant ModularForm.E₄`) in a module that does not import Mathlib's
# `ModularForm.E₄`; for such a module the line is put back to `open ModularForm` (nothing to hide, so the same names are
# opened) in a copy under .lake/intake_build_p2/src/, and the copy is compiled. One line per module into sp_build.log
# ("fixed" marks the copies); stops at the first other failure.
# Usage (repository root): sh intake/raw/plans_2026-11-12/p2_theta/build_sp.sh [first-module]
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/p2_theta
SRC=intake/raw/plans_2026-11-02/sphere_packing_mathinc/port
B=$PWD/.lake/intake_build_p2
FX=$B/src
mkdir -p $B/log $FX
go=${1:+no}; [ -z "$1" ] && : > $D/sp_build.log
cl() { lake env sh -c "LEAN_PATH=\$LEAN_PATH:$B lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -R $1 -o $B/$2.olean -i $B/$2.ilean $1/$2.lean" > $B/log/$3.txt 2>&1; }
for m in $(cat $D/sp_order.txt); do
  [ "$m" = "$1" ] && go=
  [ -n "$go" ] && continue
  p=$(echo $m | tr . /); mkdir -p $B/$(dirname $p) $FX/$(dirname $p)
  s=$(date +%s); fx=
  if cl $SRC $p $m; then r=ok; else r=FAIL; fi
  if [ $r = FAIL ] && grep -q 'Unknown constant `ModularForm.E₄`' $B/log/$m.txt; then
    sed 's/^open ModularForm hiding E₄ E₆$/open ModularForm/' $SRC/$p.lean > $FX/$p.lean; fx=fixed
    if cl $FX $p $m; then r=ok; fi
  fi
  echo "$m $r errors $(grep -c 'error' $B/log/$m.txt) $(( $(date +%s) - s )) s $fx" >> $D/sp_build.log
  [ $r = ok ] || { grep -A6 error $B/log/$m.txt | head -30; break; }
done
