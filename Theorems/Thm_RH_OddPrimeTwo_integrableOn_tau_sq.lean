-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.integrableOn_tau_sq
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_integrableOn_tau_sq
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OddPrimeTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {h : ℝ → ℝ}

@[blueprint "thm:rh-oddprimetwo-integrableon-tau-sq"]
theorem integrableOn_tau_sq (hh : IsWindow x h) {φ : ℝ → ℝ}
    (hφ : ∀ {u : ℝ → ℝ}, IsWindow x u → IntegrableOn (fun τ => cosTransform u τ ^ 2 * φ τ) (Set.Ioi 0)) :
    IntegrableOn (fun τ => τ ^ 2 * cosTransform h τ ^ 2 * φ τ) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_integrableOn_tau_sq.solution

end

end RH.OddPrimeTwo
