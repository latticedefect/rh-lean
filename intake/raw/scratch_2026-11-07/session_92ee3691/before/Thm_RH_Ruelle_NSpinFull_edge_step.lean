-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.edge_step
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_edge_step
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- **The contraction step.** If `isingZ n J β` is nonvanishing on the whole
    polydisc, so is `isingZ n (updateEdge n J i j t) β`, for `i ≠ j` and
    `t ≥ 0`. Proof: write `isingZ n J β z = A + B·zᵢ + C·zⱼ + D·zᵢzⱼ` via
    `biaffine_split` (`A,B,C,D` are the four filtered sums of `isingWeight`,
    depending only on the spectator coordinates); form
    `Q(x,x',y,y') := (A+Bx+Cy+Dxy)·(1+ax'+ay'+x'y')` (a product of two
    independently nonvanishing multi-affine forms, the second being the
    already-proven 2-spin kernel `Full.single_edge_nonvanishing` with real
    `a = exp(-2βt) ∈ (0,1]`); contract `(x,x') → u` via `asano_general`
    (applied for each fixed `y,y'`), then contract `(y,y') → v` via
    `asano_general` again; the result is exactly
    `A + aB·u + aC·v + D·uv ≠ 0` on the bidisc, which — by the four
    weight-ratio facts above, re-assembled through `biaffine_split` applied
    to `updateEdge n J i j t` — is exactly `isingZ n (updateEdge n J i j t) β`
    evaluated at `u = zᵢ, v = zⱼ`. -/
@[blueprint "thm:rh-ruelle-nspinfull-edge-step"]
theorem edge_step (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hZ : ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n J β z ≠ 0)
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (ht : 0 ≤ t) :
    ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n (updateEdge n J i j t) β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_edge_step.solution

end

end RH.Ruelle.NSpinFull
