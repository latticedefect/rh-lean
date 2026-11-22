#!/bin/sh
# Elaborates HawkingRungs.lean with `#print axioms` appended, against the olean ErgoTemp in .lake/hecke_touch_scratch/ (from
# build_codes.sh) and the lake build (Vendor.Whole.Nov16). Output: HawkingRungs.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_hawking.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build"
[ -f $B/ErgoTemp.olean ] || sh $H/build_codes.sh > /dev/null 2>&1
t0=$(date +%s)
{ cat $H/HawkingRungs.lean; for n in hawking_continuation zero_clock_continued planck_of_bogoliubov fermi_of_bogoliubov gamma_planck kap_eq_kp omg_eq_kerr kap_dual kap_three_four kap_le kap_cold omg_two planck_cold superradiance_survives kap_of_yRung yRung_cold zRung_cold kap_eq_ads ads_pair ads_min hawkingPage_photon_rung confined_iff_small_bh polyakovMass_low hagedorn_one polyakovMass_le_one yRung_inv golden_pair tAdS_neg inv_kap_ads low_hawkingPage_pair low_horizons kap_neg_band born_ward first_law_high first_law_low horizon_speed compressed_ratio compressed_rest compressed_lt_half compressed_low compressed_golden one_dim zero_dim below_one_eighthTurn crossing_real_on_circle kerr_complex_horizons zero_rest_hole mirror_cancel_half mirror_on_line; do echo "#print axioms RH.HawkingRungs.$n"; done; } > $B/HawkingRungsAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/HawkingRungsAxioms.lean" > $H/HawkingRungs.out 2>&1
echo "== HawkingRungs: exit $?, $(( $(date +%s) - t0 )) s"
cat $H/HawkingRungs.out
