-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean@3fa75e06 (whole file; commit 3fa75e06, Asano contraction in general) :: ClassicalRH.LeeYang.AsanoLemma.asano_general
-- (intake copy intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean; laid out at the pin as module Plans.Nov01.Ruelle.AsanoLemma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_AsanoLemma_asano_general
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.AsanoLemma

noncomputable section
open Complex

/-- If $A+Bx+Cy+Dxy\neq0$ for all $\|x\|,\|y\|<1$, then $\|D\|\le\|A\|$ and $A+Dz\neq0$ for all $\|z\|<1$ (Asano contraction lemma). Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — Asano contraction: nonvanishing of a biaffine form on the bidisc gives |D| ≤ |A| and A + Dz ≠ 0, the core step of the multivariate Lee-Yang theorem. -/
@[blueprint "thm:rh-ruelle-asanolemma-asano-general"]
theorem asano_general (A B C D : ℂ)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ‖D‖ ≤ ‖A‖ ∧ ∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_AsanoLemma_asano_general.solution

end

end RH.Ruelle.AsanoLemma
