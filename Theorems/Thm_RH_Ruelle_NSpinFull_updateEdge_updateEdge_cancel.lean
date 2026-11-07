-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.updateEdge_updateEdge_cancel
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_updateEdge_updateEdge_cancel
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For symmetric $J$, subtracting $J_{ij}$ on edge $(i,j)$ and then adding it back returns $J$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — edge-update lemma supporting the Lee-Yang induction on edges. -/
@[blueprint "thm:rh-ruelle-nspinfull-updateedge-updateedge-cancel"]
lemma updateEdge_updateEdge_cancel (n : ℕ) (J : Fin n → Fin n → ℝ)
    (hJ_symm : ∀ p q, J p q = J q p) (i j : Fin n) :
    updateEdge n (updateEdge n J i j (-(J i j))) i j (J i j) = J := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_updateEdge_updateEdge_cancel.solution

end

end RH.Ruelle.NSpinFull
