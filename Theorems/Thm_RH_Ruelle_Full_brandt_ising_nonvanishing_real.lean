-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Full.lean@3fa75e06 (whole file; commit 3fa75e06, the edge step of the n-spin induction) :: ClassicalRH.LeeYang.Full.brandt_ising_nonvanishing_real
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Full.lean; laid out at the pin as module Plans.Nov01.Ruelle.Full = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Full_brandt_ising_nonvanishing_real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Full

noncomputable section
open Complex

/-- Two-spin Lee–Yang nonvanishing on every edge: for a real matrix `A` with entries in `[0, 1]` and every `‖z k‖ < 1`, each pair `i < j` has `1 + A i j * z i + A i j * z j + z i * z j ≠ 0`. -/
@[blueprint "thm:rh-ruelle-full-brandt-ising-nonvanishing-real"]
theorem brandt_ising_nonvanishing_real
    (n : ℕ) (A : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hA_le_one : ∀ i j, A i j ≤ 1)
    (_hA_symm : ∀ i j, A i j = A j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    ∀ (i j : Fin n), i < j →
      1 + (A i j : ℂ) * z i + (A i j : ℂ) * z j + z i * z j ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Full_brandt_ising_nonvanishing_real.solution

end

end RH.Ruelle.Full
