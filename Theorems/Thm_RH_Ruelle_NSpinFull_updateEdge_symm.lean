-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.updateEdge_symm
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_updateEdge_symm
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- If $J$ is symmetric then so is $J$ with $t$ added on the edge $(i,j)$ and $(j,i)$. Proof path: new door rh_of_primon_stages (feeds sealed RH.Hurwitz.riemannHypothesis_of_zeroFree_limit) — support lemma: edge update -/
@[blueprint "thm:rh-ruelle-nspinfull-updateedge-symm"]
lemma updateEdge_symm (n : ℕ) (J : Fin n → Fin n → ℝ) (hJ : ∀ p q, J p q = J q p)
    (i j : Fin n) (t : ℝ) : ∀ p q, updateEdge n J i j t p q = updateEdge n J i j t q p := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_updateEdge_symm.solution

end

end RH.Ruelle.NSpinFull
