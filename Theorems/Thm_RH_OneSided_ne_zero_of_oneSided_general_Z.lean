-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedZ.lean@88d75438 (lines 5-189; commit 88d75438, the Landau step for any entire function with no real zero right of one half) :: RH.OneSided.ne_zero_of_oneSided_general_Z
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedZ.lean; laid out at the pin as module Plans.Nov15.OneSidedZ = config preamble + lines 5-189 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_ne_zero_of_oneSided_general_Z
import Definitions.Def_NonnegativeMellinBoundary
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open DesertTargetAudit.V305

/-- **The door for a general multiplier.** With the relation
`D · Z · (transform of r) = −N · Z′ + E · Z` (`D`, `N`, `E` entire) and a one-sided bound
`σ · r(x) ≤ C x^ε`, `Z` has no zero on `Re s > ½ + ε` at points where `N ≠ 0`.
Proof path: the one-sided door for readers of `Λ` against any kernel; `N` is the kernel's transform. -/
@[blueprint "thm:rh-onesided-ne-zero-of-onesided-general-z"]
theorem ne_zero_of_oneSided_general_Z (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) (hZreal : ∀ t : ℝ, 1 / 2 < t → Z (t : ℂ) ≠ 0)
    (r : ℝ → ℝ) (D N E : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hN : Differentiable ℂ N) (hE : Differentiable ℂ E)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re →
      D s * Z s * tailMellin r s = -(N s * deriv Z s) + E s * Z s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) (hN₀ : N s₀ ≠ 0) : Z s₀ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_ne_zero_of_oneSided_general_Z.solution

end

end RH.OneSided
