#!/bin/sh
# Elaborates SpinReal.lean with `#print axioms` appended, against RH_StoppedHole in .lake/hecke_touch_scratch/ (from
# build_squash.sh) and the outside tree. Output: SpinReal.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_spinreal.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/RH_StoppedHole.olean ] || sh $H/build_squash.sh > /dev/null 2>&1
t0=$(date +%s)
{ cat $H/SpinReal.lean; for n in spin_re_im pair_horizons spin_real_iff spin_of_half zeta_spin_of_grh lfun_spin_of_grh zeta_spin_of_vWin_hyps lfun_spin_of_vWin_hyps spinAxis_values zero_dim_flip rung_zeros_on_horizons leftover_half leftover_is_rest leftover_glue hasDerivAt_cpow_real half_plane_mode mode_on_line zeta_mode_of_grh lfun_mode_of_grh; do echo "#print axioms RH.SpinReal.$n"; done; } > $B/SpinRealAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/SpinRealAxioms.lean" > $H/SpinReal.out 2>&1
echo "== SpinReal: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/SpinReal.out
