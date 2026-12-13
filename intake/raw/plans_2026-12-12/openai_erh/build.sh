#!/bin/sh
# Compiles the openai_erh folder with `lake env lean` into .lake/openai_erh_scratch/:
# - the record files it uses, when missing there (the lake build of this checkout is absent): Definitions/Def_RH_Golden_Chi5,
#   Solutions/S_RH_riemann_hypothesis_of_zeta_ne_zero, Vendor/Whole/Nov08/GoldenResidue (modules under their own names);
# - RootGRH: Theorems/Thm_RH_generalized_riemann_hypothesis.lean less its `import Architect` and `@[blueprint` lines;
# - their statement layer under Theorem 1.1 (40 modules from sources/lean, ported by port_layer.py) into
#   .lake/openai_erh_scratch/oai/ under their module names;
# - ERHDefs (their definitions), ERHNodes, ERHDoors (modules), then GoldenDoor, RootCheck, ERHUnder, CountJoin, LevelJoin, AlpoLevel (Alpöge's level, record text), GmJoin, OneSitePrice, ManySitePrice, ManySiteLevelZ, ExcessJoin, CodeTensor, DoublingChain, FrobTorus, ConstructionE8, ConstructionA, Rung32 (about 3 min of kernel checks), Split32
#   (the kernel enumerates the 2^16 words of RM(2,5), about 6 min) and Isometry32 (the 2^16 words of the QR code, about 6 min)
#   (FrobTorus imports the record's Dickson port, plans_2026-10-31/cfsg/Dickson.lean, compiled once as module Dickson, about 3 min);
# - Axioms.lean: `#print axioms` for every theorem of the folder.
# Output: ERHDefs.out, ERHNodes.out, ERHDoors.out, GoldenDoor.out, RootCheck.out, ERHUnder.out, CountJoin.out, LevelJoin.out,
# AlpoLevel.out, GmJoin.out, OneSitePrice.out, ManySitePrice.out, ManySiteLevelZ.out, ExcessJoin.out, CodeTensor.out, DoublingChain.out, FrobTorus.out, ConstructionE8.out, ConstructionA.out, Rung32.out, Split32.out, Isometry32.out,
# Axioms.out.
# ERHDefs, AlpoLevel and ConstructionA are in the tree (Vendor/Whole/Dec12/OpenaiErh/, built by lake); the files here import
# them by their tree names, so lake's path must precede this folder's scratch on LEAN_PATH.
# Usage (repository root): sh intake/raw/plans_2026-12-12/openai_erh/build.sh
set -e
echo "superseded: this folder's Lean is in the tree (NOTES.md, In the tree); no scratch builds (CLAUDE.md)" >&2; exit 1
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-12/openai_erh
O=.lake/openai_erh_scratch
mkdir -p $O/Definitions $O/Solutions $O/Vendor/Whole/Nov08
LP="$PWD/$O/oai:$PWD/$O:\$LEAN_PATH"
for m in Definitions/Def_RH_Golden_Chi5 Solutions/S_RH_riemann_hypothesis_of_zeta_ne_zero Vendor/Whole/Nov08/GoldenResidue; do
  if [ ! -f $O/$m.olean ]; then
    t0=$(date +%s)
    lake env sh -c "LEAN_PATH=$LP lean --root=. -o $O/$m.olean -i $O/$m.ilean $m.lean" > $O/$(basename $m).log 2>&1 || { cat $O/$(basename $m).log; exit 1; }
    echo "== $m: $(( $(date +%s) - t0 )) s"
  fi
done
if [ ! -f $O/Dickson.olean ]; then
  t0=$(date +%s)
  lake env lean --root=intake/raw/plans_2026-10-31/cfsg -o $O/Dickson.olean -i $O/Dickson.ilean intake/raw/plans_2026-10-31/cfsg/Dickson.lean > $O/Dickson.log 2>&1 || { cat $O/Dickson.log; exit 1; }
  echo "== Dickson: $(( $(date +%s) - t0 )) s"
fi
python3 -I $D/port_layer.py $O/oai OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
sed -e '/^import Architect$/d' -e '/^@\[blueprint/d' Theorems/Thm_RH_generalized_riemann_hypothesis.lean > $O/RootGRH.lean
lake env lean --root=$O -o $O/RootGRH.olean -i $O/RootGRH.ilean $O/RootGRH.lean > $O/RootGRH.log 2>&1 || { cat $O/RootGRH.log; exit 1; }
for m in ERHNodes ERHDoors; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/$m.olean -i $O/$m.ilean $D/$m.lean" > $D/$m.out 2>&1 || { cat $D/$m.out; exit 1; }
  echo "== $m: $(( $(date +%s) - t0 )) s"
done
for m in GoldenDoor RootCheck ERHUnder CountJoin LevelJoin GmJoin OneSitePrice ManySitePrice ManySiteLevelZ ExcessJoin CodeTensor DoublingChain FrobTorus ConstructionE8 Rung32 Split32 Isometry32; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/$m.olean -i $O/$m.ilean $D/$m.lean" > $D/$m.out 2>&1 || { cat $D/$m.out; exit 1; }
  echo "== $m: $(( $(date +%s) - t0 )) s"
done
{
  echo "import GoldenDoor"; echo "import RootCheck"; echo "import ERHUnder"; echo "import CountJoin"; echo "import LevelJoin"; echo "import GmJoin"; echo "import OneSitePrice"; echo "import ManySitePrice"; echo "import ManySiteLevelZ"; echo "import ExcessJoin"; echo "import CodeTensor"; echo "import DoublingChain"; echo "import FrobTorus"; echo "import ConstructionE8"; echo "import Isometry32"
  for n in dedekindZeta_criticalLine heckeCriticalStrip_of_criticalLine artinCriticalStrip_of_criticalLine \
    heckeOfDirichlet exists_heckeLFunction exists_artinLFunction \
    absNorm_span_natCast eq_span_of_absNorm_eq cardinality_ideals_rat dedekindZeta_rat absNorm_prime primeEquiv \
    zeta_ne_zero_of_rat CriticalLine.riemannHypothesis dirichletCriticalLine_of_heckeCriticalStrip \
    generalizedRH_of_dirichletCriticalLine riemannHypothesis_of_dirichletCriticalLine \
    dedekindZeta_zeros_re_of_criticalLine golden_dedekindZeta_zeros_re_of_criticalLine \
    generalized_riemann_hypothesis_of_dirichletCriticalLine \
    riemannHypothesis dirichletCriticalLine_of_nodes generalizedRH_of_nodes golden_dedekindZeta_zeros_re_of_node; do
    echo "#print axioms RH.OpenAIERH.$n"
  done
  for n in primeTarget hasDigitPrimes arithmeticBound gainLowerBound criticalLine_iff criticalLine_of_inputs \
    riemannHypothesis_of_inputs criticalLine_of_nodes riemannHypothesis_of_nodes; do
    echo "#print axioms RH.OpenAIERH.Under.$n"
  done
  echo "#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.critical_line_of_comparison"
  for n in isFrob_iff sum_weight_pPlaces mass_galPow mass_eq_charSum frobCount_eq_charSums primeWeight_eq_charSums \
    sumLamChi_eq_prime_add frobRiesz_eq_sumLamChi levelMass_eq indicator_eq_powSum levelMass_eq_powSum \
    levelCount_eq sum_rieszPrimes_eq_primeRiesz levelRiesz_eq sum_range_pow_eq_sum_zpowers levelRiesz_eq_zpowers \
    pchar_of_apply_coprime pchar_of_injective sum_Nt_cyc cyc_o sumLamChi_of gm_cyc_eq bandWeight_eq_charSums \
    excess_iff_charSums bandPrimes_coprime_of_large excess_iff_charSums_of_large; do
    echo "#print axioms RH.OpenAIERH.Join.$n"
  done
  for n in price_scalar real_scalar price_drop total_drop_le levelZ_price soft_zero le_soft soft_le \
    price_blocks_singleton price_blocks_le le_price_blocks integer_sum_exceeds_max manySite_drop \
    manySite_drop_singleton levelZ_manySite code_eq_tpow code_pure sum_hole_mul sum_code_mul walsh_walsh \
    price_walsh_le price_le_walsh price_walsh_eq_of_v_two price_walsh_two_adic rung_disc rung_horizons \
    rung_frobenius rung_inversion ergo_pole ergo_equator flip_double frob_double card_cube walsh_walsh_frob \
    single_hole e8_rung frob_inversion_doubles photon_frob_torus e8_frob_torus gram_rootB e8Inv_mul rootB_recon \
    rootB_mem phi_mem self_orth even_dot gram_phi phi_injective phi_surjective constructionA_e8 code_row_word \
    rowCode_orth constrA_even_dot constrA_iso gram_even det_isUnit rmGen_eq rm_orth rm_W rm_gram rm_inv rm_recon rm_U \
    rm_lattice qrGen_eq qr_orth qr_W qr_gram qr_inv qr_recon qr_U qr_lattice rung32_kerr rung32_frob_torus \
    testBit_wordOfF rmGenF_eq_mask vecMul_rm_eq exists_vecNat allR_spec rm_enum card_filter_range rm_minword_closed \
    fourthPoint_rm qr_cert_ok not_fourthPoint_qr wtF_comp rank32_codes_differ qrGen_eq_V vecMul_mask_eq qr_enum \
    qr_no_weight4 frameV_mem qr_root liftZ_mem rank32_lattices_not_isometric; do
    echo "#print axioms RH.OpenAIERH.Tensor.$n"
  done
} > $O/Axioms.lean
lake env sh -c "LEAN_PATH=$LP lean $O/Axioms.lean" > $D/Axioms.out 2>&1 || { cat $D/Axioms.out; exit 1; }
for f in ERHDefs ERHNodes ERHDoors GoldenDoor RootCheck ERHUnder CountJoin LevelJoin AlpoLevel GmJoin OneSitePrice ManySitePrice ManySiteLevelZ ExcessJoin CodeTensor DoublingChain FrobTorus ConstructionE8 ConstructionA Rung32 Split32 Isometry32 Axioms; do echo "-- $f.out"; cat $D/$f.out; done
