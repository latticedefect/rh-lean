-- GENERATED definitions from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.Jsealed, RH.ConnectRuelle.Jmass
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Thesis.Ramanujan167 Matrix

/-- The thesis's `J167 = (B + B^T) / 6`, written on the sealed `brandt167`. -/
def Jsealed (i j : Fin 15) : ℝ := ((brandt167 i j + brandt167 j i : ℤ) : ℝ) / 6

end

end RH.ConnectRuelle

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Thesis.Ramanujan167 Matrix

/-- The mass-symmetrised coupling `m_i * B_ij` (integer valued, symmetric by `brandt167_selfAdjoint`). -/
def Jmass (i j : Fin 15) : ℝ := ((mass167 i * brandt167 i j : ℤ) : ℝ)

end

end RH.ConnectRuelle
