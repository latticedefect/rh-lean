-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.poly_strip
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_poly_strip
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex

/-- A nonzero real polynomial with all roots in $|\mathrm{Im}|\le b$ is carried by $N$ cosine steps to a nonzero real polynomial whose roots satisfy $\mathrm{Im}^2\le\max(b^2-Na^2,0)$. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — polynomial case of de Bruijn: real poly with roots in |Im|≤b ⇒ N cosine steps give Im² ≤ max(b²-N a²,0) -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-poly-strip"]
theorem poly_strip {Q : ℂ[X]} (hQ : IsReal Q) (hQ0 : Q ≠ 0) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ z, Q.eval z = 0 → |z.im| ≤ b) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    IsReal ((cosStep a)^[N] Q) ∧ (cosStep a)^[N] Q ≠ 0 ∧
      ∀ z, ((cosStep a)^[N] Q).eval z = 0 → z.im ^ 2 ≤ max (b ^ 2 - N * a ^ 2) 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_poly_strip.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
