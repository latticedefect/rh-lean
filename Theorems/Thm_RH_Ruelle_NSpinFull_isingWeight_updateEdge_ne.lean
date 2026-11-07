-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.isingWeight_updateEdge_ne
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_isingWeight_updateEdge_ne
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- If neither $i$ nor $j$ is in $S$, adding $t$ on edge $(i,j)$ does not change the weight of $S$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — weight lemma under an edge update, supporting the Lee-Yang induction on edges. -/
@[blueprint "thm:rh-ruelle-nspinfull-isingweight-updateedge-ne"]
lemma isingWeight_updateEdge_ne (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n)
    (t : ℝ) (S : Finset (Fin n)) (hiS : i ∉ S) (hjS : j ∉ S) :
    isingWeight n (updateEdge n J i j t) β S = isingWeight n J β S := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_isingWeight_updateEdge_ne.solution

end

end RH.Ruelle.NSpinFull
