-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.lee_yang_n_spin_ferromagnetic
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_lee_yang_n_spin_ferromagnetic
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- n-spin Lee–Yang theorem for the ferromagnetic Ising model: for `β > 0` and a nonnegative symmetric `J` (entries also `≤ 1`, an unused hypothesis), the Ising partition function `isingZ n J β z` is nonzero whenever every `‖z k‖ < 1`. -/
@[blueprint "thm:rh-ruelle-nspinfull-lee-yang-n-spin-ferromagnetic"]
theorem lee_yang_n_spin_ferromagnetic
    (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (_hJ_le_one : ∀ i j, J i j ≤ 1)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ n J β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_lee_yang_n_spin_ferromagnetic.solution

end

end RH.Ruelle.NSpinFull
