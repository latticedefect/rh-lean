#!/bin/sh
# Compiles ChessboardRungs (module, into .lake/chessboard_rungs_scratch/, gitignored) and then ThermalChessboard.lean with
# `#print axioms` for its theorems appended (a scratch copy in the same directory; no olean of it, no seal).
# Output: ThermalChessboard.out. About 1 to 2 min (imports Mathlib and sealed Theorems/ modules from .lake/build).
# Usage (repository root): sh intake/raw/plans_2026-11-20/chessboard_rungs/build_thermal.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-20/chessboard_rungs
O=.lake/chessboard_rungs_scratch
mkdir -p $O
[ -f $O/ChessboardRungs.olean ] || lake env lean -R $D -o $O/ChessboardRungs.olean -i $O/ChessboardRungs.ilean $D/ChessboardRungs.lean
{ cat $D/ThermalChessboard.lean; for n in thermal_le_one cosh_add_sq_lt thermal_hankel_det_neg thermal_not_reflectionPositive thermal_translation_two_nonneg schwarz_of_gram chessboard_of_gram tpair_schwarz schwarz_of_tpair oneCoin_thermal_chessboard stability_of_rungs riemannHypothesis_of_rungs rung_three weilForm_double carry_split riemannHypothesis_of_splitCarry; do echo "#print axioms RH.ThermalChessboard.$n"; done; } > $O/ThermalChessboardAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean $O/ThermalChessboardAxioms.lean" > $D/ThermalChessboard.out 2>&1
echo "== ThermalChessboard: exit $?, $(grep -c 'error' $D/ThermalChessboard.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/ThermalChessboard.out
