#!/bin/sh
# This folder's Lean is in the tree (CLAUDE.md "The loop"): OAIStatements and PhaseIndependence are filed by unit 64
# (Vendor.Dec13.OAIStatements, Vendor.Dec13.PhaseIndependence, Definitions.Def_U64_*, Theorems.Thm_RH_PhaseIndependence_*);
# PrimeTouch, GoldenWick, PhaseJoins, AngleValuation and DeltaAngles are Vendor.Whole.Dec13.PhaseIndependence.<File>.
# Builds those five, one target at a time (lake), then prints `#print axioms` for each of their theorems (Axioms.lean,
# output axioms.out). ShtukaWire.lean is still here: it moves once shtuka_rungs' ShtukaFamily and ShtukaRungs and
# rank16_holonomy's Rank16MassGap are in the tree (its last compile is in NOTES.md).
# Usage (repository root): sh intake/raw/plans_2026-12-13/phase_independence/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/phase_independence
for M in PrimeTouch GoldenWick AngleValuation PhaseJoins DeltaAngles; do
  t0=$(date +%s)
  lake build Vendor.Whole.Dec13.PhaseIndependence.$M > /dev/null 2>&1
  echo "== $M: exit $?, $(( $(date +%s) - t0 )) s"
done
lake env lean $D/Axioms.lean > $D/axioms.out 2>&1
echo "== axioms: exit $?"
cat $D/axioms.out
