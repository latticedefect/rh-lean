import Vendor.Nov01.Connect167
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_GoldenFive
import Mathlib.LinearAlgebra.Matrix.Permutation
open Matrix
-- the proposed definition's body is Connect167's, by rfl
example : RH.Thesis.FLT167.frobMat = RH.Thesis.Ramanujan167.frob167.permMatrix ℤ := rfl
-- the two vector facts with the body unfolded (the proofs the vendored module uses)
example : (RH.Thesis.Ramanujan167.frob167.permMatrix ℤ) *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1 := by decide +kernel
example : (RH.Thesis.Ramanujan167.frob167.permMatrix ℤ) *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold2 := by decide +kernel
