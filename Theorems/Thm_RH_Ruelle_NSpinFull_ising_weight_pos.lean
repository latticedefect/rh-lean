-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.ising_weight_pos
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_ising_weight_pos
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

/-- Every Ising weight $\exp(-2\beta\,\mathrm{cut}(S))$ is a positive real. -/
@[blueprint "thm:rh-ruelle-nspinfull-ising-weight-pos"]
lemma ising_weight_pos (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (S : Finset (Fin n)) :
    (0 : ℝ) < Real.exp (-2 * β * (S.sum fun i =>
      (Finset.univ \ S).sum fun j => J i j)) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_ising_weight_pos.solution

end

end RH.Ruelle.NSpinFull
