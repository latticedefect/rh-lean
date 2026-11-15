-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedDoor.lean@253d45b5 (lines 8-247; commit 253d45b5, the abstract one-sided step for zetaReg) :: RH.OneSided.zetaReg_ne_zero_of_oneSided
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedDoor.lean; laid out at the pin as module Plans.Nov15.OneSidedDoor = config preamble + lines 8-247 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_zetaReg_ne_zero_of_oneSided
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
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
open RH.Collab.Mellin DesertTargetAudit.V305

/-- **A one-sided bound gives a zero-free half-plane.** Let `r` be a reader with the Mellin relation
`D(s) · zetaReg(s) · ∫₁^∞ x^(−s−½) r(x) dx = −zetaReg′(s) − zetaSing(s) · zetaReg(s)` on `Re s > r1`, `D` entire and
nonzero at real points right of `½`. If for one sign `σ` and some `ε > 0`, `σ · r(x) ≤ C · x^ε` for every `x > 1`, then
`zetaReg` has no zero on `Re s > ½ + ε`. Proof path: the smooth form of Seth Schultz's V305 (one fixed sign suffices), by
Landau's theorem on Mellin transforms of nonnegative functions; the Riesz readers are its instances. -/
@[blueprint "thm:rh-onesided-zetareg-ne-zero-of-onesided"]
theorem zetaReg_ne_zero_of_oneSided (r : ℝ → ℝ) (D : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re →
      D s * zetaReg s * tailMellin r s = -deriv zetaReg s - zetaSing s * zetaReg s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) : zetaReg s₀ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_OneSided_zetaReg_ne_zero_of_oneSided.solution

end

end RH.OneSided
