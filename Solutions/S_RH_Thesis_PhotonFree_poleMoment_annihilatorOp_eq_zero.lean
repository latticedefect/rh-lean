-- GENERATED from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.poleMoment_annihilatorOp_eq_zero
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.PhotonFree = the
-- config preamble + lines 129-218 of the copy) with helpers from RiemannHypothesis/PairGramExpansion.lean, RiemannHypothesis/ExplicitFormulaWindows.lean, RiemannHypothesis/Annihilator.lean, RiemannHypothesis/ZoneTwoTaper.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_PhotonFree_poleMoment_annihilatorOp_eq_zero.solution`;
-- 15 inline helper(s) kept `private` in their source namespaces: ['isWindow_hasCompactSupport', 'isWindow_pencil', 'mellinWindow', 'deriv_support', 'deriv_smooth', 'isWindow_deriv2', "mellinWindow_deriv'", 'mellinWindow_deriv', 'mellinWindow_deriv2', 'mellinWindow_pencil', 'isWindow_quarticFactor', 'mellinWindow_quarticFactor', 'isWindow_annihilatorOp', 'mellinWindow_annihilatorOp', 'mellinWindow_annihilatorOp_eq_zero'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Annihilator', 'Def_RH_Thesis_WeilForm'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Annihilator
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

section

/-

The two named bricks of `PairGram.pair_cauchy_schwarz` (ledger
2026-07-11, driven by the main session): `hclosed` (windows are closed
under linear combination) and `hexp` (the quadratic expansion of
`weilForm` along a pencil g₁ + t·g₂), from the bilinearity of the
three ingredients — poleMoment and cosTransform are integrals of
g-linear integrands; autocorr is an integral of a g-bilinear
integrand; primeComb is a finite sum of autocorr values. Integrability
throughout from smooth + compactly-supported (the `IsWindow` fields,
via `Continuous.integrable_of_hasCompactSupport`).
Background lane: no root-socket claim.
-/

namespace RH.Thesis.PairGramExpansion

open MeasureTheory
open scoped ArithmeticFunction

/-- A window has compact support (as `HasCompactSupport`). -/
private theorem isWindow_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    HasCompactSupport g := by
  refine HasCompactSupport.intro
    (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with h | h
  · calc Real.log x / 2 < -w := by linarith
      _ ≤ |w| := neg_le_abs w
  · exact lt_of_lt_of_le h (le_abs_self w)

/-- **Window closure**: the window class at level `x` is closed under
the pencil `g₁ + t·g₂`. -/
private theorem isWindow_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) :
    IsWindow x (fun w => g₁ w + t * g₂ w) where
  smooth := h₁.smooth.add (contDiff_const.mul h₂.smooth)
  even := fun w => by simp [h₁.even w, h₂.even w]
  support := fun w hw => by simp [h₁.support w hw, h₂.support w hw]

end RH.Thesis.PairGramExpansion

end

section

namespace RH.Thesis.ExplicitFormulaWindows

open RH.Thesis MeasureTheory

noncomputable section

/-- The window's Mellin root: the pole leg `e^{−w/2}` dressed by `e^{ρw}` — the
multiplicative Θ_E8 direction evaluated at ρ. -/
private noncomputable def mellinWindow (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

end
end RH.Thesis.ExplicitFormulaWindows

end

section

/-

Piece A of the ANNIHILATOR KNIFE (ledger 2026-07-11, design fixed;
main session's hands). Differentiation is a Mellin multiplier:
`M(g', ρ) = −(ρ−½)·M(g, ρ)` (integration by parts, boundaries free by
compact support), so real even polynomials `P((ρ−½)²)` act on windows
as even-order differential operators — parity, smoothness, and support
all preserved. Consequence (pieces B/C, next): the FINITE local danger
set of any off-line zero (`danger_height_bounded`) can be ANNIHILATED
— exact zeros, not domination — while ρ₀'s own term survives (rigidity
forbids accidental root collisions) and on-line terms stay real-squared
harmless (P real on the critical line). The quantifier order that
defeated T8/T9/T10 (select-then-shrink) is replaced by: ρ₀ → finite
locals → FIXED P → a → 0.
Background lane: no root-socket claim.
-/

namespace RH.Thesis.Annihilator

open MeasureTheory PairGramExpansion
open RH.Thesis.ExplicitFormulaWindows

/-- The derivative of a window vanishes outside the support band. -/
private theorem deriv_support {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    {w : ℝ} (hw : Real.log x / 2 < |w|) : deriv g w = 0 := by
  have hev : g =ᶠ[nhds w] 0 := by
    have hopen : IsOpen {v : ℝ | Real.log x / 2 < |v|} :=
      isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hw] with v hv
    exact hg.support v hv
  rw [hev.deriv_eq]
  simp

/-- The derivative of a window is smooth with the same support band
(parity flips — hence the even-order discipline downstream). -/
private theorem deriv_smooth {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg.smooth).2

/-- **The second derivative of a window is a window** — even-order
derivatives preserve all three fields. -/
private theorem isWindow_deriv2 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow x (deriv (deriv g)) where
  smooth := (contDiff_infty_iff_deriv.mp (deriv_smooth hg)).2
  even := by
    intro w
    have hodd : ∀ v, deriv g (-v) = -deriv g v := by
      intro v
      have hge : g = fun u => g (-u) := funext fun u => (hg.even u).symm
      have h1 : deriv (fun u => g (-u)) v = -deriv g (-v) :=
        deriv_comp_neg g v
      rw [← hge] at h1
      linarith [h1]
    have h2 : deriv (fun u => deriv g (-u)) w = -deriv (deriv g) (-w) :=
      deriv_comp_neg (deriv g) w
    have h3 : (fun u => deriv g (-u)) = -(deriv g) := funext fun u => by
      simpa using hodd u
    rw [h3, deriv.neg] at h2
    linarith [h2]
  support := by
    intro w hw
    have hev : deriv g =ᶠ[nhds w] 0 := by
      have hopen : IsOpen {v : ℝ | Real.log x / 2 < |v|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact deriv_support hg hv
    rw [hev.deriv_eq]
    simp

/-- **The Mellin multiplier identity** (support-and-smoothness form —
evenness deliberately NOT required, since first derivatives are odd):
differentiation multiplies the window transform by `−(ρ − ½)`.
Integration by parts; boundaries vanish by compact support. -/
private theorem mellinWindow_deriv' {L : ℝ} {g : ℝ → ℝ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ w, L < |w| → g w = 0) (ρ : ℂ) :
    mellinWindow (deriv g) ρ = -(ρ - 1 / 2) * mellinWindow g ρ := by
  unfold mellinWindow
  set c : ℂ := ρ - 1 / 2 with hc
  have hgdiff : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hsm).1
  have hu : ∀ w : ℝ, HasDerivAt (fun w : ℝ => (g w : ℂ))
      ((deriv g w : ℝ) : ℂ) w := by
    intro w
    exact HasDerivAt.ofReal_comp (hgdiff w).hasDerivAt
  have hv : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (c * Complex.exp (c * w)) w := by
    intro w
    have hz : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
        (Complex.exp (c * (w : ℂ)) * c) (w : ℂ) := by
      exact ((Complex.hasDerivAt_exp (c * (w : ℂ))).comp (w : ℂ)
        ((hasDerivAt_id (w : ℂ)).const_mul c)).congr_deriv (by simp)
    simpa [mul_comm] using hz.comp_ofReal
  have hgcs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) ?_
    intro w hw
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    apply hsupp
    rcases hw with h | h
    · calc L < -w := by linarith
        _ ≤ |w| := neg_le_abs w
    · exact lt_of_lt_of_le h (le_abs_self w)
  have hdcs : HasCompactSupport (deriv g) := hgcs.deriv
  have hsuppuv : ∀ w : ℝ, L < |w| →
      (g w : ℂ) * Complex.exp (c * w) = 0 := by
    intro w hw
    rw [hsupp w hw]
    simp
  have htop : Filter.Tendsto (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop L] with w hw
    exact (hsuppuv w (lt_of_lt_of_le hw (le_abs_self w))).symm
  have hbot : Filter.Tendsto (fun w : ℝ => (g w : ℂ) * Complex.exp (c * w))
      Filter.atBot (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_lt_atBot (-L)] with w hw
    refine (hsuppuv w ?_).symm
    calc L < -w := by linarith
      _ ≤ |w| := neg_le_abs w
  have hint1 : MeasureTheory.Integrable fun w : ℝ =>
      (g w : ℂ) * (c * Complex.exp (c * w)) := by
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * (c * Complex.exp (c * w)) :=
      (Complex.continuous_ofReal.comp hsm.continuous).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * (c * Complex.exp (c * w)) :=
      (hgcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hint2 : MeasureTheory.Integrable fun w : ℝ =>
      ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) := by
    have hdc : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hsm).2.continuous
    have hcont : Continuous fun w : ℝ =>
        ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
      (Complex.continuous_ofReal.comp hdc).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
      (hdcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hint3 : MeasureTheory.Integrable
      ((fun w : ℝ => (g w : ℂ)) * fun w : ℝ => Complex.exp (c * (w : ℂ))) := by
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * Complex.exp (c * (w : ℂ)) :=
      (Complex.continuous_ofReal.comp hsm.continuous).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp' : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * Complex.exp (c * (w : ℂ)) :=
      (hgcs.comp_left (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have hkey : (∫ w : ℝ, (g w : ℂ) * (c * Complex.exp (c * w)))
      = -∫ w : ℝ, ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w) :=
    MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun w _ => hu w) (fun w _ => hv w) hint1 hint2 hint3
  calc (∫ w : ℝ, ((deriv g w : ℝ) : ℂ) * Complex.exp (c * w))
      = -∫ w : ℝ, (g w : ℂ) * (c * Complex.exp (c * w)) := by
        rw [hkey]; ring
    _ = -c * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
        congr 1; funext w; ring
    _ = -(ρ - 1 / 2) * ∫ w : ℝ, (g w : ℂ) * Complex.exp (c * w) := by
        rw [hc]

/-- The window version of the multiplier identity. -/
private theorem mellinWindow_deriv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (ρ : ℂ) :
    mellinWindow (deriv g) ρ = -(ρ - 1 / 2) * mellinWindow g ρ :=
  mellinWindow_deriv' hg.smooth hg.support ρ

/-- **The even multiplier**: the second derivative multiplies the
window transform by `(ρ − ½)²` — the annihilator's atomic factor.
Two applications of the multiplier identity; the intermediate (odd)
first derivative needs only smoothness and support, which it has. -/
private theorem mellinWindow_deriv2 {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (ρ : ℂ) :
    mellinWindow (deriv (deriv g)) ρ
      = (ρ - 1 / 2) ^ 2 * mellinWindow g ρ := by
  rw [mellinWindow_deriv' (contDiff_infty_iff_deriv.mp hg.smooth).2
      (fun w hw => deriv_support hg hw) ρ,
    mellinWindow_deriv hg ρ]
  ring

/-- Linearity of the window transform over a real-coefficient pencil. -/
private theorem mellinWindow_pencil {x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) (t : ℝ) (ρ : ℂ) :
    mellinWindow (fun w => g₁ w + t * g₂ w) ρ
      = mellinWindow g₁ ρ + t * mellinWindow g₂ ρ := by
  unfold mellinWindow
  have mk : ∀ {g : ℝ → ℝ}, IsWindow x g → MeasureTheory.Integrable
      fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
    intro g hg
    have hcont : Continuous fun w : ℝ =>
        (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      (Complex.continuous_ofReal.comp hg.smooth.continuous).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have hsupp : HasCompactSupport fun w : ℝ =>
        (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ((isWindow_hasCompactSupport hg).comp_left
        (g := Complex.ofReal) rfl).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have i₁ := mk h₁
  have i₂ := mk h₂
  rw [show (fun w : ℝ => ((g₁ w + t * g₂ w : ℝ) : ℂ)
        * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
      = fun w : ℝ => (g₁ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
          + (t : ℂ) * ((g₂ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
    from funext fun w => by push_cast; ring]
  rw [MeasureTheory.integral_add i₁ (i₂.const_mul _),
    MeasureTheory.integral_const_mul]

/-- The quartic factor of a window is a window. -/
private theorem isWindow_quarticFactor {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (r : ℂ) : IsWindow x (quarticFactor r g) := by
  have h4 : IsWindow x (deriv (deriv (deriv (deriv g)))) :=
    isWindow_deriv2 (isWindow_deriv2 hg)
  have h2 : IsWindow x (deriv (deriv g)) := isWindow_deriv2 hg
  have hstep : IsWindow x (fun w => deriv (deriv (deriv (deriv g))) w
      + (-(2 * r.re)) * deriv (deriv g) w) :=
    PairGramExpansion.isWindow_pencil h4 h2 (-(2 * r.re))
  have e : quarticFactor r g = fun w =>
      (fun v => deriv (deriv (deriv (deriv g))) v
        + (-(2 * r.re)) * deriv (deriv g) v) w
      + Complex.normSq r * g w := by
    funext w; unfold quarticFactor; ring
  rw [e]
  exact PairGramExpansion.isWindow_pencil hstep hg (Complex.normSq r)

/-- The quartic factor's multiplier identity. -/
private theorem mellinWindow_quarticFactor {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (r : ℂ) (ρ : ℂ) :
    mellinWindow (quarticFactor r g) ρ
      = ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)
        * mellinWindow g ρ := by
  have h4 : IsWindow x (deriv (deriv (deriv (deriv g)))) :=
    isWindow_deriv2 (isWindow_deriv2 hg)
  have h2 : IsWindow x (deriv (deriv g)) := isWindow_deriv2 hg
  have hstep : IsWindow x (fun w => deriv (deriv (deriv (deriv g))) w
      + (-(2 * r.re)) * deriv (deriv g) w) :=
    PairGramExpansion.isWindow_pencil h4 h2 (-(2 * r.re))
  have e : quarticFactor r g = fun w =>
      (fun v => deriv (deriv (deriv (deriv g))) v
        + (-(2 * r.re)) * deriv (deriv g) v) w
      + Complex.normSq r * g w := by
    funext w; unfold quarticFactor; ring
  rw [e, mellinWindow_pencil hstep hg (Complex.normSq r) ρ,
    mellinWindow_pencil h4 h2 (-(2 * r.re)) ρ,
    mellinWindow_deriv2 (isWindow_deriv2 hg) ρ,
    mellinWindow_deriv2 hg ρ]
  have hns : ((Complex.normSq r : ℝ) : ℂ) = r * (starRingEnd ℂ) r := by
    rw [← Complex.mul_conj]
  have hre : ((r.re : ℝ) : ℂ) = (r + (starRingEnd ℂ) r) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  push_cast
  rw [hns, hre]
  ring

/-- The annihilator of a window is a window. -/
private theorem isWindow_annihilatorOp {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∀ rs : List ℂ, IsWindow x (annihilatorOp rs g)
  | [] => hg
  | r :: rs => isWindow_quarticFactor (isWindow_annihilatorOp hg rs) r

/-- **THE ANNIHILATOR MULTIPLIER THEOREM**: the operator's transform is
the real even polynomial `Π ((ρ−½)² − r)((ρ−½)² − r̄)` times the
window's — the knife's dressing, kernel-complete. -/
private theorem mellinWindow_annihilatorOp {x : ℝ} {g : ℝ → ℝ}
    (hg : IsWindow x g) (rs : List ℂ) (ρ : ℂ) :
    mellinWindow (annihilatorOp rs g) ρ
      = (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
          * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod
        * mellinWindow g ρ := by
  induction rs with
  | nil => simp [annihilatorOp]
  | cons r rs ih =>
    rw [show annihilatorOp (r :: rs) g = quarticFactor r (annihilatorOp rs g)
      from rfl]
    rw [mellinWindow_quarticFactor (isWindow_annihilatorOp hg rs) r ρ, ih]
    simp [List.map_cons, List.prod_cons]
    ring

end RH.Thesis.Annihilator

end

section

namespace RH.Thesis.ZoneTwoTaper

open Complex Real MeasureTheory
open RH.Thesis.ExplicitFormulaWindows
open RH.Thesis.Annihilator

/-- The dressed transform vanishes at every annihilated point. -/
private theorem mellinWindow_annihilatorOp_eq_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    {rs : List ℂ} {ρ' : ℂ} (hmem : ((ρ' - 1 / 2) ^ 2) ∈ rs) :
    mellinWindow (annihilatorOp rs g) ρ' = 0 := by
  rw [mellinWindow_annihilatorOp hg rs ρ']
  have hzero : (0 : ℂ) ∈ rs.map (fun r => ((ρ' - 1 / 2) ^ 2 - r)
      * ((ρ' - 1 / 2) ^ 2 - (starRingEnd ℂ) r)) :=
    List.mem_map.mpr ⟨(ρ' - 1 / 2) ^ 2, hmem, by rw [sub_self, zero_mul]⟩
  rw [List.prod_eq_zero hzero, zero_mul]

end RH.Thesis.ZoneTwoTaper

end

section

namespace RH.Thesis.PhotonFree

open MeasureTheory
open RH.Thesis.Annihilator

/-- A root `¼ = (0 − ½)²` in the dressing kills the pole moment. -/
theorem _root_.P2MW.S_RH_Thesis_PhotonFree_poleMoment_annihilatorOp_eq_zero.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {rs : List ℂ}
    (h : (1 / 4 : ℂ) ∈ rs) : poleMoment (annihilatorOp rs g) = 0 := by
  have hq : ((0 : ℂ) - 1 / 2) ^ 2 = 1 / 4 := by norm_num
  have h0 := ZoneTwoTaper.mellinWindow_annihilatorOp_eq_zero hg (ρ' := 0) (by rw [hq]; exact h)
  unfold ExplicitFormulaWindows.mellinWindow at h0
  have hfun : (fun w : ℝ => ((annihilatorOp rs g w : ℝ) : ℂ) * Complex.exp (((0 : ℂ) - 1 / 2) * (w : ℂ)))
      = fun w : ℝ => (((annihilatorOp rs g w) * Real.exp (-w / 2) : ℝ) : ℂ) := by
    funext w; push_cast; congr 2; ring
  rw [hfun, integral_complex_ofReal] at h0
  unfold poleMoment
  exact_mod_cast h0

end RH.Thesis.PhotonFree

end
