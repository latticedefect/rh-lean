-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_le_of_zero_free_filled
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_le_of_zero_free_filled
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open RH.Thesis.Polya

/-- A zero-free half-plane $\mathrm{Re}\,s>\theta$ gives $\Lambda\le(\theta-\tfrac12)^2/2$ with no further hypothesis. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — WIRING: Λ_T ≤ (θ-½)²/2 from zero-free Re s>θ, unconditional -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-lambdat-le-of-zero-free-filled"]
theorem lambdaT_le_of_zero_free_filled {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) : LambdaT ≤ (θ - 1 / 2) ^ 2 / 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_le_of_zero_free_filled.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
