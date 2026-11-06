-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean@3fa75e06 (whole file; commit 3fa75e06, the primon ferromagnet) :: RHClose.PrimonFerromagnet.free_gas_zero_re_half
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonFerromagnet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_PrimonFerromagnet_free_gas_zero_re_half
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.PrimonFerromagnet

noncomputable section
open Complex

/-- S19's finite gas, restated: the zeros of `∏ (1 + p_i^{½-s})` lie on `Re s = ½`
(from `primonZ_zero_re` with `J = 0`, or directly from `PrimonGasLeeYang.finite_gas_zero_re`
shifted by `½`). -/
@[blueprint "thm:rh-ruelle-primonferromagnet-free-gas-zero-re-half"]
theorem free_gas_zero_re_half (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ)
    (h : ∏ i, (1 + (p i : ℂ) ^ ((1 / 2 : ℂ) - s)) = 0) : s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_PrimonFerromagnet_free_gas_zero_re_half.solution

end

end RH.Ruelle.PrimonFerromagnet
