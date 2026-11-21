-- Scratch for paper/path_2026-11-20.md: #print axioms on intake modules built by plans_2026-11-20/family_upper/test.sh
-- into .lake/intake_build_nov20 (oleans checked newer than their sources).
-- Run: lake env sh -c "LEAN_PATH=$PWD/.lake/intake_build_nov20:\$LEAN_PATH LEAN_NUM_THREADS=4 lean paper/scratch_path/AxiomsNov20.lean"
import FamilyDoor
import FamilyUpper
import UpperLandau
import GzAuxiliary
#print axioms RH.FamilyDoor.riemannHypothesis_of_Gm_bound
#print axioms RH.FamilyDoor.everyCharacter_of_char_bounds
#print axioms RH.FamilyUpper.riemannHypothesis_of_Gm_upper
#print axioms RH.FamilyUpper.everyCharacter_of_char_upper
#print axioms RH.FamilyUpper.widen_core_ge_three_of_char_upper
#print axioms RH.UpperLandau.ne_zero_of_upper
#print axioms RH.UpperLandau.riemannHypothesis_of_Gz_upper
#print axioms RH.GzAuxiliary.Gz_le_factorial
#print axioms RH.GzAuxiliary.riemannHypothesis_of_gzAux
#print axioms RH.GzAuxiliary.riemannHypothesis_of_gzAuxM
#print axioms RH.GzAuxiliary.exists_aux_rounding_once
