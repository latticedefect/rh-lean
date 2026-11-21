-- Scratch for paper/path_2026-11-20.md: #print axioms on intake modules built by plans_2026-11-20/level_join/build.sh
-- (and scratch/firstrung_build.sh) into .lake/level_join_scratch (oleans checked newer than their sources).
-- Run: lake env sh -c "LEAN_PATH=$PWD/.lake/level_join_scratch:\$LEAN_PATH LEAN_NUM_THREADS=4 lean paper/scratch_path/AxiomsLevelJoin.lean"
import FamilyJoin
import LatchClose
import FirstRung
import HeckeTwoTrace
#print axioms RH.LevelJoin.Family.Gm_eq_level
#print axioms RH.LevelJoin.Family.zeroFree_of_level_bound
#print axioms RH.LatchClose.riemannHypothesis_of_deficit_lower
#print axioms RH.LatchClose.riemannHypothesis_of_phi4_lower
#print axioms RH.LatchClose.FirstRung.ramanujanAt_two_of_lt_five
#print axioms RH.LevelJoin.HeckeTwo.riemannHypothesis_of_levelRiesz
