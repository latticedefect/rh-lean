-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.lee_yang_at_level_167
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_lee_yang_at_level_167
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- **The framework's Lee-Yang at level 167 for n spins.**

    Specialization to the Brandt matrix B_q(167):
    - n = 15 (or H(p) for general p)
    - J = normalized Brandt matrix (Eichler: nonneg, symm after normalization)
    - β = inverse temperature

    The partition function of the Ising model on B_q(167) is nonvanishing
    inside the polydisc at every temperature. -/
@[blueprint "thm:rh-ruelle-nspinfull-lee-yang-at-level-167"]
theorem lee_yang_at_level_167
    (J : Fin 15 → Fin 15 → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_le_one : ∀ i j, J i j ≤ 1)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 J β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_lee_yang_at_level_167.solution

end

end RH.Ruelle.NSpinFull
