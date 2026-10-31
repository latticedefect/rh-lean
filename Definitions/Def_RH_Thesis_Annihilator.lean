-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Annihilator.lean@677706748 :: RiemannHypothesis.Annihilator.quarticFactor, RiemannHypothesis.Annihilator.annihilatorOp
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/Annihilator.lean; laid out at the pin as module RiemannHypothesis.Annihilator = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Annihilator

open MeasureTheory

/-- One real quartic annihilator factor: as an operator,
`deriv⁴ − 2·Re r·deriv² + |r|²·id`; as a multiplier,
`((ρ−½)² − r)·((ρ−½)² − conj r)` — real coefficients from the
conjugate pairing. -/
noncomputable def quarticFactor (r : ℂ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun w => (deriv (deriv (deriv (deriv g))) w - 2 * r.re * deriv (deriv g) w)
    + Complex.normSq r * g w

/-- The full annihilator operator over a root list. -/
noncomputable def annihilatorOp : List ℂ → (ℝ → ℝ) → ℝ → ℝ
  | [], g => g
  | r :: rs, g => quarticFactor r (annihilatorOp rs g)

end RH.Thesis.Annihilator
