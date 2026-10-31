-- GENERATED definitions from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.theta, RH.Thesis.CC.Skel.IsSonin, RH.Thesis.CC.Skel.sonTr, RH.Thesis.CC.Skel.archPart, RH.Thesis.CC.Skel.epsForm, RH.Thesis.CC.Skel.SoninDominatesEval
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean; laid out at the pin as module Plans.Oct31.Skeleton = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.SetNotation

namespace RH.Thesis.CC.Skel

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- The scaling action `ϑ(g)` on functions of the additive line:
`(ϑ(g)ξ)(x) = ∫ g(w) e^{-w/2} ξ(x e^{-w}) dw`  (`ρ = e^w`, `(ϑ(ρ)ξ)(x) = ρ^{-1/2} ξ(x/ρ)`). -/
noncomputable def theta (g : ℝ → ℝ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ w, ((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ξ (x * Real.exp (-w))

open scoped FourierTransform in
/-- **Sonin's space at cutoff `l`** (Schwartz members): even, vanishing on `[-l, l]`, with Fourier transform
vanishing on `[-l, l]`.  CC use `l = 1`. -/
def IsSonin (l : ℝ) (ξ : SchwartzMap ℝ ℂ) : Prop :=
  (∀ x, ξ (-x) = ξ x) ∧ (∀ x, |x| ≤ l → ξ x = 0) ∧ (∀ y : ℝ, |y| ≤ l → 𝓕 (ξ : ℝ → ℂ) y = 0)

/-- **The Sonin trace** `Tr(ϑ(g) S ϑ(g)*) = Σ_k ‖ϑ(g) ξ_k‖²` over an orthonormal basis of Sonin's space,
as a supremum over finite orthonormal families of Schwartz Sonin functions (valued in `[0, ∞]`). -/
noncomputable def sonTr (g : ℝ → ℝ) : ENNReal :=
  ⨆ (n : ℕ) (ξ : Fin n → SchwartzMap ℝ ℂ)
    (_ : ∀ i, IsSonin 1 (ξ i))
    (_ : ∀ i j, ∫ x, ξ i x * (starRingEnd ℂ) (ξ j x) = if i = j then 1 else 0),
    ∑ i, ENNReal.ofReal (∫ x, ‖theta g (ξ i) x‖ ^ 2)

/-- The archimedean part of `weilForm`. -/
noncomputable def archPart (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

/-- The Sonin-trace remainder: `E(g) = ∫ autocorr(g)(t) ε(t) dt` (= `∫ f(ρ⁻¹) ε(ρ) d*ρ`, `f = g*g*`). -/
noncomputable def epsForm (ε : ℝ → ℝ) (g : ℝ → ℝ) : ℝ := ∫ t, autocorr g t * ε t

/-- Hypothesis needed to remove `ĝ(0) = 0` via inequality (5): on photon-free windows the Sonin trace
dominates `17 ĝ(0)²`.  NOT implied by anything in CC and not known to hold (it is the Schur-complement
statement in the direction `ĝ(0)`; the pole term `2·poleMoment²` vanishes on photon-free windows and cannot help). -/
def SoninDominatesEval : Prop :=
  ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    17 * (∫ w, g w) ^ 2 ≤ (sonTr g).toReal

end RH.Thesis.CC.Skel
