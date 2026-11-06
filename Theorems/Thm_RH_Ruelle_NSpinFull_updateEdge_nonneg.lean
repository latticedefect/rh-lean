-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.updateEdge_nonneg
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_updateEdge_nonneg
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- If $J\ge0$ and $t\ge0$ then adding $t$ on edge $(i,j)$ keeps all entries nonnegative. -/
@[blueprint "thm:rh-ruelle-nspinfull-updateedge-nonneg"]
lemma updateEdge_nonneg (n : ℕ) (J : Fin n → Fin n → ℝ) (hJ : ∀ p q, 0 ≤ J p q)
    (i j : Fin n) (t : ℝ) (ht : 0 ≤ t) : ∀ p q, 0 ≤ updateEdge n J i j t p q := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_updateEdge_nonneg.solution

end

end RH.Ruelle.NSpinFull
