-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.ising_weight_le_one
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_ising_weight_le_one
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For ferromagnetic coupling and positive temperature, all weights are at most 1.
    This is because the exponent -2β * (nonneg sum) is nonpositive
    (corrected sign — see module docstring; the ported `ising_weight_ge_one`
    was for the antiferromagnetic `+β` exponent and is false for this
    definition). -/
@[blueprint "thm:rh-ruelle-nspinfull-ising-weight-le-one"]
lemma ising_weight_le_one (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (hβ : 0 < β) (hJ : ∀ i j, 0 ≤ J i j) (S : Finset (Fin n)) :
    Real.exp (-2 * β * (S.sum fun i =>
      (Finset.univ \ S).sum fun j => J i j)) ≤ 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_ising_weight_le_one.solution

end

end RH.Ruelle.NSpinFull
