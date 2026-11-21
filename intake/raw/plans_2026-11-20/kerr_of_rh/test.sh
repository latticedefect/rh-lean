#!/bin/sh
# Checks KerrMechanism.lean (or the file given) with `lake env lean` (no `lake build`, no seal). Its intake imports
# (KerrOrbits, LadderBridge, QuaternionLadder, GoldenTree, E8Block, GoldenArithmetic of plans_2026-11-17/ym_gap_newer)
# are read from the modules that folder's test.sh compiled into .lake/intake_build_ymnewer/; GoldenArithmetic's
# GoldenResidue from .lake/intake_build/, and their own imports from .lake/intake_build_ympencil/ and .lake/intake_ym/,
# the search path of ym_gap_newer/test.sh. Every other import is a built module.
# Usage (repository root): sh intake/raw/plans_2026-11-20/kerr_of_rh/test.sh [file]
set -e
cd "$(dirname "$0")/../../../.."
F=${1:-intake/raw/plans_2026-11-20/kerr_of_rh/KerrMechanism.lean}
B=$PWD/.lake
LEAN_NUM_THREADS=4 lake env sh -c "LEAN_PATH=$B/intake_build_ymnewer:\$LEAN_PATH:$B/intake_build_ympencil:$B/intake_build:$B/intake_ym lean $F"
