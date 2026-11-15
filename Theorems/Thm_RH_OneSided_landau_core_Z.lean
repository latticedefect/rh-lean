-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedZ.lean@88d75438 (lines 5-189; commit 88d75438, the Landau step for any entire function with no real zero right of one half) :: RH.OneSided.landau_core_Z
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedZ.lean; laid out at the pin as module Plans.Nov15.OneSidedZ = config preamble + lines 5-189 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_landau_core_Z
import Definitions.Def_NonnegativeMellinBoundary
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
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
import Mathlib.Data.Set.Defs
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

/-- **The Landau step.** Let the reader `r` satisfy `D(s) · Z(s) · ∫₁^∞ x^(−s−½) r(x) dx = R(s)` on `Re s > r1`, with
`D`, `R` entire and `D` nonzero at real points right of `½`. If `σ · r(x) ≤ C · x^ε` for one sign and all `x > 1`, there is
`T`, holomorphic on `Re s > ½ + ε`, with `(s − b) · D · Z · T = C · D · Z − σ (s − b) R` there, `b = ½ + ε`.
Proof path: Landau's theorem applied to `C x^ε − σ r ≥ 0`; the common part of every one-sided door. -/
@[blueprint "thm:rh-onesided-landau-core-z"]
theorem landau_core_Z (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) (hZreal : ∀ t : ℝ, 1 / 2 < t → Z (t : ℂ) ≠ 0)
    (r : ℝ → ℝ) (D R : ℂ → ℂ) (hD : Differentiable ℂ D) (hR : Differentiable ℂ R)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → D s * Z s * tailMellin r s = R s)
    (σ : ℝ) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {z : ℂ | 1 / 2 + ε < z.re} ∧
      ∀ z : ℂ, 1 / 2 + ε < z.re →
        (z - ((1 / 2 + ε : ℝ) : ℂ)) * (D z * Z z) * T z
          = (C : ℂ) * (D z * Z z) - (σ : ℂ) * ((z - ((1 / 2 + ε : ℝ) : ℂ)) * R z) := by p2m_exact_reverting @P2MW.S_RH_OneSided_landau_core_Z.solution

end

end RH.OneSided
