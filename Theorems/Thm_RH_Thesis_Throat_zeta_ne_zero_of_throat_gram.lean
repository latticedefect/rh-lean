-- GENERATED statement from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.zeta_ne_zero_of_throat_gram
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean; laid out at the pin as module Plans.Oct31.ThroatGram = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_zeta_ne_zero_of_throat_gram
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Throat

open RH.Thesis MeasureTheory

@[blueprint "thm:thesis-throat-zeta-ne-zero-of-throat-gram"]
theorem zeta_ne_zero_of_throat_gram (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x, 1 < x → ‖u x‖ ≤ 1)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g →
      IntegrableOn (fun τ => cosTransform g τ ^ 2 * kPos τ) (Set.Ioi 0) ∧
      IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0))
    (hpos : ∀ x, 1 < x → ∀ g, IsWindow x g →
      2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kPos τ) = ‖A x g‖ ^ 2)
    (hneg : ∀ x, 1 < x → ∀ g, IsWindow x g →
      (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ) + 2 * primeComb x g
        ≤ (inner ℝ (u x) (A x g)) ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_zeta_ne_zero_of_throat_gram.solution

end RH.Thesis.Throat
