-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.chain_ends_at_rh
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_chain_ends_at_rh
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- Assuming `DeBruijnStrip` and a zero-free half-plane: $0\le\Lambda\le(\theta-\tfrac12)^2/2$, the bound is 0 iff $\theta=\tfrac12$, and $\Lambda\le0$ implies RH. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — zero-free θ ⇒ 0≤Λ_T≤(θ-½)²/2, bound=0 iff θ=½, Λ_T≤0 ⇒ RH -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-chain-ends-at-rh"]
theorem chain_ends_at_rh (hDB : DeBruijnStrip) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    (0 ≤ LambdaT ∧ LambdaT ≤ lambdaBound θ) ∧ (lambdaBound θ = 0 ↔ θ = 1 / 2) ∧
      (LambdaT ≤ 0 → _root_.RiemannHypothesis) := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_chain_ends_at_rh.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
