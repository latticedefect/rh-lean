#!/bin/sh
# RH.PrimeDimensions, RH.GeometricClock and RH.CrossThread are in the tree (Vendor/Whole/Nov21/, `lake build` them).
# Compiles into .lake/phase_independence_scratch/, reading (not editing) intake modules from their folders:
# RH.GoldenResidue (plans_2026-11-08/golden_residue, needs Definitions.Def_RH_Golden_Chi5), RH.GluedGenus
# (plans_2026-12-12/glued_genus, Mathlib only) and RH.Rank16Holonomy's Rank16Defs (plans_2026-12-13/rank16_holonomy); then
# this folder's OAIStatements, PhaseIndependence (imports Vendor.Whole.Nov07.KerrComplexTime), PrimeTouch (imports
# Vendor.Whole.Nov16.TouchStep), GoldenWick, PhaseJoins, AngleValuation and DeltaAngles; then ShtukaWire; then prints
# `#print axioms` for every theorem of the last seven files. The lake modules named must be built (`lake build <module>`).
# Each `lean` runs with `-M 10000 -j 2` (`-M 16000` for GluedGenus, which peaks near 10.3 GB) (a memory cap: an uncapped run
# beside another session's `lake build` was killed for memory on 2026-12-13). DeltaAngles takes a few minutes (`τ(p)` by
# `decide +kernel`).
# ShtukaWire also needs, compiled here from their folders: the glued_genus / rank16_holonomy chain (E8Holonomy,
# Congruence691, Cyclotomic16, Rank16Reduction, Rank16Holonomy, Rank16Count, Rank16MassGap, UnitaryTransfer), shtuka_rungs'
# ShtukaFamily and ShtukaRungs, openai_erh's ERHNodes and ERHDoors and alpoge_statements' Compare and CompareKerr (against the
# tree's Vendor.Whole.Dec12.OpenaiErh.ERHDefs, which ShtukaRungs imports: the copies built earlier against the bare ERHDefs
# would declare RH.OpenAIERH.CriticalLine twice). Already built elsewhere: .lake/shtuka_rungs_scratch (SSGenus, MyersPerry;
# shtuka_rungs/build.sh), .lake/glued_genus_scratch (HeckeTouch, Ladder, KerrOrbits, GenusHalfStep, ErgoTemp; glued_genus's
# script), .lake/intake_build_fltram, _bram, _ymnewer, .lake/alpoge_scratch (KerrOfRH), OpenAI's port in .lake/oai_port_scratch
# (plans_2026-12-12/openai_erh/port/build.py; its Comparison.CriticalLine is compiled there by this script if missing) and the
# tree modules Vendor.Whole.Dec12.OpenaiErh.* (`lake build`). This folder's build goes first on the search path (the
# glued_genus scratch holds older copies of OAIStatements and PhaseIndependence); the port goes before the lake path (the
# tree's OAIPort lib, `.lake/build/lib/lean/OAI/`, is partly built, and Lean takes the first root holding an `OAI` folder) and
# before openai_erh_scratch (the file system is case-insensitive: openai_erh_scratch/oai would answer for `OAI.*`), and
# openai_erh_scratch goes last (its Vendor/ folder would hide the tree's).
# Outputs: <module>.out, axioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-13/phase_independence/build.sh
cd "$(dirname "$0")/../../../.."
R=$PWD
D=intake/raw/plans_2026-12-13/phase_independence
B=.lake/phase_independence_scratch
mkdir -p $B
P="$R/$B:$R/.lake/shtuka_rungs_scratch:$R/.lake/glued_genus_scratch:$R/.lake/intake_build_fltram:$R/.lake/intake_build_bram"
P="$P:$R/.lake/oai_port_scratch:\$LEAN_PATH:$R/.lake/intake_build_ymnewer:$R/.lake/alpoge_scratch"
P="$P:$R/.lake/openai_erh_scratch/oai:$R/.lake/openai_erh_scratch"
dep() { # dep <folder under intake/raw> <module> <memory cap in MB>
  lake env sh -c "LEAN_PATH=$P lean -M $3 -j 2 --root=intake/raw/$1 -o $B/$2.olean -i $B/$2.ilean intake/raw/$1/$2.lean" \
    > $B/$2.log 2>&1
  echo "== $2 (read from intake/raw/$1, compiled here): exit $?"
}
dep plans_2026-11-08/golden_residue GoldenResidue 10000
dep plans_2026-12-12/glued_genus GluedGenus 16000
dep plans_2026-12-13/rank16_holonomy Rank16Defs 10000
PS=intake/raw/plans_2026-12-12/openai_erh/port/src; PO=$R/.lake/oai_port_scratch
CL=OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CriticalLine
if [ ! -f $PO/$CL.olean ]; then
  lake env sh -c "LEAN_PATH=$PO:\$LEAN_PATH lean -M 16000 --tstack=400000 -DautoImplicit=false --root=$PS -o $PO/$CL.olean -i $PO/$CL.ilean $PS/$CL.lean" > /dev/null 2>&1
  echo "== port $CL (compiled into .lake/oai_port_scratch): exit $?"
fi
for M in OAIStatements PhaseIndependence PrimeTouch GoldenWick PhaseJoins AngleValuation DeltaAngles; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$P lean -M 10000 -j 2 --root=$D -o $B/$M.olean -i $B/$M.ilean $D/$M.lean" > $D/$M.out 2>&1
  echo "== $M: exit $?, $(( $(date +%s) - t0 )) s"
done
dep plans_2026-12-12/glued_genus E8Holonomy 10000
dep plans_2026-12-12/glued_genus Congruence691 10000
dep plans_2026-12-13/rank16_holonomy Cyclotomic16 10000
dep plans_2026-12-13/rank16_holonomy Rank16Reduction 10000
dep plans_2026-12-13/rank16_holonomy Rank16Holonomy 10000
dep plans_2026-12-12/glued_genus Rank16Count 10000
dep plans_2026-12-13/rank16_holonomy Rank16MassGap 10000
dep plans_2026-12-12/glued_genus UnitaryTransfer 10000
dep plans_2026-12-13/shtuka_rungs ShtukaFamily 10000
dep plans_2026-12-12/openai_erh ERHNodes 10000
dep plans_2026-12-12/openai_erh ERHDoors 10000
dep plans_2026-12-13/alpoge_statements Compare 10000
dep plans_2026-12-13/alpoge_statements CompareKerr 10000
dep plans_2026-12-13/shtuka_rungs ShtukaRungs 10000
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean -M 10000 -j 2 --root=$D -o $B/ShtukaWire.olean -i $B/ShtukaWire.ilean $D/ShtukaWire.lean" > $D/ShtukaWire.out 2>&1
echo "== ShtukaWire: exit $?, $(( $(date +%s) - t0 )) s"
A=$B/Axioms.lean
{ for M in PhaseIndependence PrimeTouch GoldenWick PhaseJoins AngleValuation DeltaAngles ShtukaWire; do echo "import $M"; done
  for M in PhaseIndependence PrimeTouch GoldenWick PhaseJoins AngleValuation DeltaAngles; do
    sed -n 's/^theorem \([A-Za-z0-9_.]*\).*/#print axioms RH.PhaseIndependence.\1/p' $D/$M.lean
  done
  sed -n 's/^theorem \([A-Za-z0-9_.]*\).*/#print axioms RH.PhaseIndependence.Shtuka.\1/p' $D/ShtukaWire.lean; } > $A
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$P lean -M 10000 -j 2 $A" > $D/axioms.out 2>&1
echo "== axioms: exit $?, $(( $(date +%s) - t0 )) s"
cat $D/OAIStatements.out $D/PhaseIndependence.out $D/PrimeTouch.out $D/GoldenWick.out $D/PhaseJoins.out $D/AngleValuation.out \
  $D/DeltaAngles.out $D/ShtukaWire.out $D/axioms.out
