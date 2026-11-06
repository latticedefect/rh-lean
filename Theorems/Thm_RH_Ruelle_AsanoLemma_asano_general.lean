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

/-- **The general Asano contraction lemma** (Asano 1970 / Ruelle 2010,
    Proposition 2.2). If `A + Bx + Cy + Dxy` never vanishes on the open
    unit bidisc, then `‖D‖ ≤ ‖A‖`, and consequently `A + Dz` never
    vanishes on the open unit disc. Proved by an elementary
    triangle-inequality argument: the hypothesis is used to derive, for
    each fixed `y` (resp. `x`) in the closed disc, a norm inequality
    `‖B + Dy‖ ≤ ‖A + Cy‖` (resp. `‖C + Dx‖ ≤ ‖A + Bx‖`); specializing to
    two well-chosen unit vectors and combining the two resulting
    inequalities gives `‖D‖ ≤ ‖A‖`. -/
@[blueprint "thm:rh-ruelle-asanolemma-asano-general"]
theorem asano_general (A B C D : ℂ)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ‖D‖ ≤ ‖A‖ ∧ ∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_AsanoLemma_asano_general.solution

end

end RH.Ruelle.AsanoLemma
