#!/bin/sh
# Compiles one file of this folder at the pin with `lake env lean` (no `lake build`), saving Lean's output beside it as
# <file>.out and the module into .lake/intake_build_ymnewer/ (gitignored), so that a later file of the folder can import
# it by its stem. Two imports come from earlier intake builds: `GoldenResidue` (GoldenArithmetic) from .lake/intake_build/
# (built by `/usr/bin/python3 scripts/intake_graph.py build`), `TraceConcentration` (HolonomyTrace, WindingCopies) from
# .lake/intake_build_ympencil/ (built by plans_2026-11-15/ym_krein_pencil/test.sh).
# Build order: MomentOperator GoldenTree PrimeTrees GoldenArithmetic WalkEntropy LatticeClasses Ramanujan167a
# Ramanujan167b TwoPlaces ClassField PolyakovClasses LinkHolonomy Level23 Flip167 Level167Curves HalfBlock E8Block
# HolonomyTrace WindingCopies HankelGap AxiomsCheck
# Usage (repository root): sh intake/raw/plans_2026-11-17/ym_gap_newer/test.sh <Module>
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-17/ym_gap_newer
B=.lake/intake_build_ymnewer
mkdir -p $B
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build_ympencil:$PWD/.lake/intake_build lean -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
