#!/bin/sh
# Compiles one module of this folder at the pin with plain `lean` under `lake env` (no `lake build`), one file per call.
# The .olean goes to .lake/intake_build_thesisfinal/ (gitignored) so that a later module can import it; Lean's output is
# saved as out/<Module>.out. The copies under this folder are left as they were copied (no edits).
# `SpherePacking.*` modules are the sphere-packing port of plans_2026-11-02/sphere_packing_mathinc/ (the E₂ closure that
# RHClose.EisensteinFricke imports), compiled with that port's own flags (its scripts/compile.sh).
# Usage (repository root): sh intake/raw/thesis_final_2026-11-17/test.sh <Module>
set -e
cd "$(dirname "$0")/../../.."
D=intake/raw/thesis_final_2026-11-17
B=.lake/intake_build_thesisfinal
SP=intake/raw/plans_2026-11-02/sphere_packing_mathinc/port
m=$1
case $m in
  SpherePacking.*) R=$SP ;;
  YMClosure|YMClosure.*|AxiomCheck) R=$D/15_self_energy_synthesis/lean ;;
  RHClose.*) R=$D/16_riemann_hypothesis/lean_rh_final ;;
  Framework.*) R=$D/lean ;;
  SheetSwapIcosian) R=$D/09_strong_yangmills_qed_precision/review_checks_2026-10-29/sheet_swap_icosian ;;
  *) echo "unknown module $m"; exit 2 ;;
esac
p=$(echo "$m" | tr . /)
mkdir -p "$B/$(dirname "$p")" "$D/out"
s=0
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$B lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true --root=$R -o $B/$p.olean -i $B/$p.ilean $R/$p.lean" > "$D/out/$m.out" 2>&1 || s=$?
echo "$m exit $s errors $(grep -c 'error' "$D/out/$m.out")"
exit $s
