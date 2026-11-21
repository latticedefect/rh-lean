#!/bin/sh
# Elaborates ChessboardRungs.lean with `#print axioms` for its main theorems appended (a scratch copy under
# .lake/chessboard_rungs_scratch/, gitignored; no olean, no seal). Output: ChessboardRungs.out. About 1 min (imports Mathlib).
# Usage (repository root): sh intake/raw/plans_2026-11-20/chessboard_rungs/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-20/chessboard_rungs
mkdir -p .lake/chessboard_rungs_scratch
{ cat $D/ChessboardRungs.lean; for n in count_fold chessboard count_single foldP_coinWall comp_coinWalls reach_coins chessboard_coins chessboard_coins_one exponent_div_copies exponent_div_coins pairLadder_sq two_le_pairLadder pairLadder_eq_two_iff pairLadder_of_onRung onRung_zero_iff onRung_double onRung_iterate rungs per_copy_sqrt; do echo "#print axioms RH.ChessboardRungs.$n"; done; } > .lake/chessboard_rungs_scratch/ChessboardRungsAxioms.lean
lake env lean .lake/chessboard_rungs_scratch/ChessboardRungsAxioms.lean > $D/ChessboardRungs.out 2>&1 || true
cat $D/ChessboardRungs.out
