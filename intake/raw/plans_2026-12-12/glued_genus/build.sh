#!/bin/sh
# Compiles GluedGenus.lean into .lake/glued_genus_scratch/GluedGenus.olean (module `GluedGenus`), WalkEntropy and
# LatticeClasses (plans_2026-11-17/ym_gap_newer, `YangMills.HalfStepFamily`) into .lake/intake_build_ymnewer/ when they are
# missing there, then GenusHalfStep.lean against both, E8Holonomy.lean (module `E8Holonomy`) against GluedGenus, and
# UnitaryTransfer.lean (the skeleton, module `UnitaryTransfer`) and Congruence691.lean against E8Holonomy, IndexTwo.lean
# (module `IndexTwo`) against UnitaryTransfer, FrobBridge.lean (module) against GluedGenus, Intertwiner.lean (module)
# against IndexTwo, Invariance.lean (module) against both, and SignChoice.lean against Invariance; BrandtGenus.lean
# (module) against GluedGenus and the FLT tree's class-set definitions, and ShtukaJoin.lean against BrandtGenus and the FLT
# tree's Čerednik–Drinfeld theorem (both built by `lake build` into .lake/build when missing), plans_2026-11-07's
# HeckeMatch.lean (module, read-only), HeckeCosets.lean (module, the FLT tree's local algebra) and HeckeJoin.lean
# against both; Designs.lean (Mathlib only,
# about 15 min) is run on its own:
# `lake env lean Designs.lean > Designs.out`
# and the grh-compact port (.lake/grh_port_scratch/, built first by grh_port/build.py when missing), all with
# `lake env lean`.
# Output: GluedGenus.out, GenusHalfStep.out, E8Holonomy.out, UnitaryTransfer.out, Congruence691.out, IndexTwo.out,
# FrobBridge.out, Intertwiner.out, Invariance.out, SignChoice.out, BrandtGenus.out, ShtukaJoin.out, HeckeCosets.out,
# HeckeJoin.out, SSGenus.out (SSGenus.lean against plans_2026-11-19/flt_ramanujan's FLTRamanujanLevels, its chain
# built by those folders' scripts when missing), OctGenus.out (OctGenus.lean against E8Holonomy and plans_2026-11-01's
# Octavians.lean, compiled read-only as a module when missing), Ladder.out (Ladder.lean against GluedGenus and the main
# tree's Theorems.Thm_RH_LadderRing_{tau_values,qExpansion_discriminant_coeff_tau}, built by lake build when missing),
# Rank16Count.out (Rank16Count.lean against Congruence691 and plans_2026-12-13/rank16_holonomy, compiled read-only),
# MyersPerry.out (against Ladder, Congruence691, GenusHalfStep and the record's KerrOrbits, HeckeTouch, ErgoTemp),
# Chirality.out (against plans_2026-12-13/phase_independence's PhaseIndependence, compiled read-only)
# (logs of the ym_gap_newer modules in .lake/glued_genus_scratch/).
# Usage (repository root): sh intake/raw/plans_2026-12-12/glued_genus/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-12/glued_genus
Y=intake/raw/plans_2026-11-17/ym_gap_newer
B=.lake/intake_build_ymnewer
O=.lake/glued_genus_scratch
mkdir -p $B $O
for m in WalkEntropy LatticeClasses; do
  if [ ! -f $B/$m.olean ]; then
    t0=$(date +%s)
    lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH lean --root=$Y -o $B/$m.olean -i $B/$m.ilean $Y/$m.lean" > $O/$m.log 2>&1 || { cat $O/$m.log; exit 1; }
    echo "== $m: $(( $(date +%s) - t0 )) s"
  fi
done
t0=$(date +%s)
lake env lean --root=$D -o $O/GluedGenus.olean -i $O/GluedGenus.ilean $D/GluedGenus.lean > $D/GluedGenus.out 2>&1 || { cat $D/GluedGenus.out; exit 1; }
echo "== GluedGenus: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/$B:\$LEAN_PATH lean --root=$D -o $O/GenusHalfStep.olean -i $O/GenusHalfStep.ilean $D/GenusHalfStep.lean" > $D/GenusHalfStep.out 2>&1 || { cat $D/GenusHalfStep.out; exit 1; }
echo "== GenusHalfStep: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$D -o $O/E8Holonomy.olean -i $O/E8Holonomy.ilean $D/E8Holonomy.lean" > $D/E8Holonomy.out 2>&1 || { cat $D/E8Holonomy.out; exit 1; }
echo "== E8Holonomy: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$D -o $O/UnitaryTransfer.olean -i $O/UnitaryTransfer.ilean $D/UnitaryTransfer.lean" > $D/UnitaryTransfer.out 2>&1 || { cat $D/UnitaryTransfer.out; exit 1; }
echo "== UnitaryTransfer: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$D -o $O/Congruence691.olean -i $O/Congruence691.ilean $D/Congruence691.lean" > $D/Congruence691.out 2>&1 || { cat $D/Congruence691.out; exit 1; }
echo "== Congruence691: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$D -o $O/IndexTwo.olean -i $O/IndexTwo.ilean $D/IndexTwo.lean" > $D/IndexTwo.out 2>&1 || { cat $D/IndexTwo.out; exit 1; }
echo "== IndexTwo: $(( $(date +%s) - t0 )) s"
if [ ! -f .lake/grh_port_scratch/Lib/ClassField/Chebotarev/FrobeniusFilter.olean ]; then
  lake env /usr/bin/python3 -I $D/grh_port/build.py 10
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/.lake/grh_port_scratch:\$LEAN_PATH lean --root=$D -o $O/FrobBridge.olean -i $O/FrobBridge.ilean $D/FrobBridge.lean" > $D/FrobBridge.out 2>&1 || { cat $D/FrobBridge.out; exit 1; }
echo "== FrobBridge: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/.lake/grh_port_scratch:\$LEAN_PATH lean --root=$D -o $O/Intertwiner.olean -i $O/Intertwiner.ilean $D/Intertwiner.lean" > $D/Intertwiner.out 2>&1 || { cat $D/Intertwiner.out; exit 1; }
echo "== Intertwiner: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/.lake/grh_port_scratch:\$LEAN_PATH lean --root=$D -o $O/Invariance.olean -i $O/Invariance.ilean $D/Invariance.lean" > $D/Invariance.out 2>&1 || { cat $D/Invariance.out; exit 1; }
echo "== Invariance: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/.lake/grh_port_scratch:\$LEAN_PATH lean $D/SignChoice.lean" > $D/SignChoice.out 2>&1 || { cat $D/SignChoice.out; exit 1; }
echo "== SignChoice: $(( $(date +%s) - t0 )) s"
CD=Vendor.FLT.Theorems.Thm_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace
if [ ! -f .lake/build/lib/lean/$(echo $CD | tr . /).olean ]; then
  t0=$(date +%s)
  lake build $CD > $O/cd_build.log 2>&1 || { tail -40 $O/cd_build.log; exit 1; }
  echo "== FLT Čerednik–Drinfeld closure: $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$D -o $O/BrandtGenus.olean -i $O/BrandtGenus.ilean $D/BrandtGenus.lean" > $D/BrandtGenus.out 2>&1 || { cat $D/BrandtGenus.out; exit 1; }
echo "== BrandtGenus: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $D/ShtukaJoin.lean" > $D/ShtukaJoin.out 2>&1 || { cat $D/ShtukaJoin.out; exit 1; }
echo "== ShtukaJoin: $(( $(date +%s) - t0 )) s"
W=intake/raw/plans_2026-11-07/weil_positivity
t0=$(date +%s)
lake env lean --root=$W -o $O/HeckeMatch.olean -i $O/HeckeMatch.ilean $W/HeckeMatch.lean > $O/HeckeMatch.log 2>&1 || { tail -40 $O/HeckeMatch.log; exit 1; }
echo "== HeckeMatch (plans_2026-11-07, read-only; its two sorry lemmas are not used here): $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env lean --root=$D -o $O/HeckeCosets.olean -i $O/HeckeCosets.ilean $D/HeckeCosets.lean > $D/HeckeCosets.out 2>&1 || { cat $D/HeckeCosets.out; exit 1; }
echo "== HeckeCosets: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $D/HeckeJoin.lean" > $D/HeckeJoin.out 2>&1 || { cat $D/HeckeJoin.out; exit 1; }
echo "== HeckeJoin: $(( $(date +%s) - t0 )) s"
if [ ! -f .lake/intake_build_fltram/FLTRamanujanLevels.olean ]; then
  t0=$(date +%s)
  lake build Vendor.FLT.Definitions.Def_ModularCurve_ComponentGroupHecke Vendor.FLT.Definitions.Def_ModularCurve_HeckeModule \
    Vendor.FLT.Definitions.Def_ModularCurve_QExpFrobeniusModL Vendor.FLT.Definitions.Def_ModularCurve_QExpReductionModL \
    Vendor.FLT.Definitions.Def_ModularCurve_ToricMonodromyPart Vendor.FLT.Definitions.Def_ModularCurve_X1 \
    Vendor.FLT.Definitions.Def_ModularCurve_XH Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions \
    Theorems.Thm_RH_ConnectLeeYang_rh_of_siteProd_approximants Theorems.Thm_RH_VitaliLeeYang_rh_of_siteProd_approximants_vitali \
    > $O/fltram_lake.log 2>&1 || { tail -40 $O/fltram_lake.log; exit 1; }
  sh intake/raw/plans_2026-11-16/brandt_ramanujan/build.sh
  sh intake/raw/plans_2026-11-19/flt_ramanujan/build_inputs.sh
  sh intake/raw/plans_2026-11-19/flt_ramanujan/test.sh RamanujanFromWeil > /dev/null
  sh intake/raw/plans_2026-11-19/flt_ramanujan/test_inputs.sh FLTRamanujanLevels > /dev/null
  echo "== flt_ramanujan chain (plans_2026-11-16/brandt_ramanujan, plans_2026-11-19/flt_ramanujan): $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/.lake/intake_build_fltram:$PWD/.lake/intake_build_bram:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean -M 30000 $D/SSGenus.lean" > $D/SSGenus.out 2>&1 || { cat $D/SSGenus.out; exit 1; }
echo "== SSGenus: $(( $(date +%s) - t0 )) s"
C=intake/raw/plans_2026-11-01/connect_groups
if [ ! -f $O/Octavians.olean ]; then
  t0=$(date +%s)
  lake env lean --root=$C -o $O/Octavians.olean -i $O/Octavians.ilean $C/Octavians.lean > $O/Octavians.log 2>&1 || { tail -40 $O/Octavians.log; exit 1; }
  echo "== Octavians (plans_2026-11-01/connect_groups, read-only): $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $D/OctGenus.lean" > $D/OctGenus.out 2>&1 || { cat $D/OctGenus.out; exit 1; }
echo "== OctGenus: $(( $(date +%s) - t0 )) s"
if [ ! -f .lake/build/lib/lean/Theorems/Thm_RH_LadderRing_tau_values.olean ] || \
   [ ! -f .lake/build/lib/lean/Theorems/Thm_RH_LadderRing_qExpansion_discriminant_coeff_tau.olean ]; then
  lake build Theorems.Thm_RH_LadderRing_tau_values Theorems.Thm_RH_LadderRing_qExpansion_discriminant_coeff_tau \
    > $O/ladderring_lake.log 2>&1 || { tail -40 $O/ladderring_lake.log; exit 1; }
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$D -o $O/Ladder.olean -i $O/Ladder.ilean $D/Ladder.lean" > $D/Ladder.out 2>&1 || { cat $D/Ladder.out; exit 1; }
echo "== Ladder: $(( $(date +%s) - t0 )) s"
R=intake/raw/plans_2026-12-13/rank16_holonomy
t0=$(date +%s)
for m in Rank16Defs Cyclotomic16 Rank16Reduction Rank16Holonomy; do
  lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$R -o $O/$m.olean -i $O/$m.ilean $R/$m.lean" > $O/$m.log 2>&1 || { tail -40 $O/$m.log; exit 1; }
done
echo "== rank16_holonomy (plans_2026-12-13, read-only, 4 modules): $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $D/Rank16Count.lean" > $D/Rank16Count.out 2>&1 || { cat $D/Rank16Count.out; exit 1; }
echo "== Rank16Count: $(( $(date +%s) - t0 )) s"
# MyersPerry: the record's extremal theorems, built read-only into $O (KerrOrbits from plans_2026-11-17, HeckeTouch and
# ErgoTemp from plans_2026-11-22 with their intake and main-tree dependencies)
MP_LAKE="Vendor.Whole.Nov16.TouchStep Vendor.Whole.Nov16.HorizonWindow Vendor.Whole.Nov16.Bootstrap \
  Theorems.Thm_RH_ArchEnclosure_archKernel_mono Theorems.Thm_RH_Bet_archKernel_ge_zero_val Theorems.Thm_RH_Bet_integrableOn_sq_arch \
  Theorems.Thm_RH_Connections_thesisRH_iff_rh Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW Theorems.Thm_RH_Thesis_CC_Band_kappaq_le \
  Vendor.Whole.Nov03.FillM3M7 Vendor.Whole.Nov11.BornFloor Vendor.Whole.Nov19.BrandtLatch Vendor.Whole.Nov19.CoinDoor"
MP_MISSING=0
for m in $MP_LAKE; do [ -f .lake/build/lib/lean/$(echo $m | tr . /).olean ] || MP_MISSING=1; done
if [ $MP_MISSING = 1 ]; then
  t0=$(date +%s)
  lake build $MP_LAKE > $O/myersperry_lake.log 2>&1 || { tail -40 $O/myersperry_lake.log; exit 1; }
  echo "== main-tree modules for MyersPerry (about 45 min when nothing is built): $(( $(date +%s) - t0 )) s"
fi
t0=$(date +%s)
for pair in TraceDoubling:intake/raw/plans_2026-11-15/ym_krein_pencil TraceConcentration:intake/raw/plans_2026-11-15/ym_krein_pencil \
    HolonomyTrace:intake/raw/plans_2026-11-17/ym_gap_newer EvenOddTrace:intake/raw/plans_2026-11-17/ym_gap_newer \
    KerrOrbits:intake/raw/plans_2026-11-17/ym_gap_newer HeckeTouch:intake/raw/plans_2026-11-22/hecke_touch \
    LatchClose:intake/raw/plans_2026-11-20/level_join FirstRung:intake/raw/plans_2026-11-20/level_join \
    HconvCore:intake/raw/plans_2026-11-21/hconv TowerDoors:intake/raw/plans_2026-11-21/tower_doors \
    ErgoBand:intake/raw/plans_2026-11-22/hecke_touch ErgoTemp:intake/raw/plans_2026-11-22/hecke_touch; do
  m=${pair%%:*}; d=${pair#*:}
  [ -f $O/$m.olean ] && continue
  lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/$B:\$LEAN_PATH lean --root=$d -o $O/$m.olean -i $O/$m.ilean $d/$m.lean" > $O/$m.log 2>&1 || { tail -40 $O/$m.log; exit 1; }
done
echo "== MyersPerry's read-only dependencies: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:$PWD/$B:\$LEAN_PATH lean $D/MyersPerry.lean" > $D/MyersPerry.out 2>&1 || { cat $D/MyersPerry.out; exit 1; }
echo "== MyersPerry: $(( $(date +%s) - t0 )) s"
PI=intake/raw/plans_2026-12-13/phase_independence
t0=$(date +%s)
for m in OAIStatements PhaseIndependence; do
  [ -f $O/$m.olean ] && continue
  lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean --root=$PI -o $O/$m.olean -i $O/$m.ilean $PI/$m.lean" > $O/$m.log 2>&1 || { tail -40 $O/$m.log; exit 1; }
done
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $D/Chirality.lean" > $D/Chirality.out 2>&1 || { cat $D/Chirality.out; exit 1; }
echo "== Chirality (with phase_independence read-only): $(( $(date +%s) - t0 )) s"
cat $D/GluedGenus.out $D/GenusHalfStep.out $D/E8Holonomy.out $D/UnitaryTransfer.out $D/Congruence691.out $D/IndexTwo.out $D/FrobBridge.out $D/Intertwiner.out $D/Invariance.out $D/SignChoice.out $D/BrandtGenus.out $D/ShtukaJoin.out $D/HeckeCosets.out $D/HeckeJoin.out $D/SSGenus.out $D/OctGenus.out $D/Ladder.out $D/Rank16Count.out $D/MyersPerry.out $D/Chirality.out
