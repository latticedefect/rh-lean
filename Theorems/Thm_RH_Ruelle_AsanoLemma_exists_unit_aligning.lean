-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean@3fa75e06 (whole file; commit 3fa75e06, Asano contraction in general) :: ClassicalRH.LeeYang.AsanoLemma.exists_unit_aligning
-- (intake copy intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean; laid out at the pin as module Plans.Nov01.Ruelle.AsanoLemma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_AsanoLemma_exists_unit_aligning
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.AsanoLemma

noncomputable section
open Complex

/-- For nonzero complex $u,v$ there is $w$ with $\|w\|=1$ and $uw=(\|u\|/\|v\|)\,v$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — phase alignment used in Asano's lemma. -/
@[blueprint "thm:rh-ruelle-asanolemma-exists-unit-aligning"]
theorem exists_unit_aligning {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ u * w = ((‖u‖ / ‖v‖ : ℝ) : ℂ) * v := by p2m_exact_reverting @P2MW.S_RH_Ruelle_AsanoLemma_exists_unit_aligning.solution

end

end RH.Ruelle.AsanoLemma
