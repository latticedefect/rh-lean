/-
# KnifeT2 — the height-decaying cutoff bound (Stage T2 of the domination knife)

THE one blocking construction of `KnifeConstruction.exists_window_weilForm_neg`
(the tree's knife sorry, whose closing retires the Weil-1952 citation via
`Retirement.domination`). Registered: ledger 2026-07-10 "continued 15";
spec = `KnifeConstruction.lean` Phase 11's own record.

The cutoff error `mellinWindow (detunedWindow a μ x hx) ρ − mellinWindow
(cosGaussWin a μ) ρ` is height-blind when bounded by the triangle
inequality (Phase 12 point 2 — the bound discards the oscillation
`e^{iγ′w}` entirely, and no band sum built from it is height-summable
against the Hadamard weights). This module supplies the height-DECAYING
bound via double integration by parts against the oscillatory character,
on the amplitude `A(w) = (mirrorBump x hx w − 1) · cosGaussWin a μ w ·
exp((ρ.re − ½)w)`:

* the corpus reduction (named and verified usable by the prior session,
  Phase 11): `MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`
  (`Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean`) — needs only
  three integrability facts, NO compact support (`A` decays but is not
  compactly supported);
* bump-derivative magnitudes: `ContDiffBump` gives no closed-form bound;
  use qualitative boundedness (compactly-supported continuous derivative
  attains a max — `IsCompact` + `Continuous`), the file's own idiom;
* integrability of `A, A′, A″`: Gaussian domination, the
  `integrable_gaussTail` pattern;
* the constant `B` is an unevaluated expression in `∫‖A‖, ∫‖A′‖, ∫‖A″‖`
  (the `GuinandWeil.mellinWindow_decay` idiom — not a numeral).

Background lane: no root-socket claim (this feeds T3/T4, gated next).
-/
import RiemannHypothesis.KnifeConstruction

namespace RiemannHypothesis.KnifeT2

open MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows

/-! ## Stage 1 — the resonant family's derivative ladder (closed form)

`cosGaussWin a μ w = exp(-a w²)·cos(μw)` is smooth; its first two derivatives
have EXPLICIT closed forms (computed by hand, checked by `ring` against the
`HasDerivAt.mul`/`.exp`/`.cos`/`.sin` combinator chain). These closed forms are
what let the amplitude's second derivative be bounded by an explicit
polynomial-times-Gaussian envelope (Stage 3/4 below). -/

/-- First derivative of `cosGaussWin`, closed form. -/
noncomputable def cosGaussWin1 (a μ w : ℝ) : ℝ :=
  Real.exp (-a * w ^ 2) * (-(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w))

theorem cosGaussWin1_apply (a μ w : ℝ) :
    cosGaussWin1 a μ w
      = Real.exp (-a * w ^ 2) * (-(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w)) := rfl

/-- Second derivative of `cosGaussWin`, closed form. -/
noncomputable def cosGaussWin2 (a μ w : ℝ) : ℝ :=
  Real.exp (-a * w ^ 2) *
    ((4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2) * Real.cos (μ * w) + 4 * a * μ * w * Real.sin (μ * w))

theorem cosGaussWin2_apply (a μ w : ℝ) :
    cosGaussWin2 a μ w = Real.exp (-a * w ^ 2) *
      ((4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2) * Real.cos (μ * w)
        + 4 * a * μ * w * Real.sin (μ * w)) := rfl

private lemma cosGaussWin_hasDerivAt (a μ w : ℝ) :
    HasDerivAt (cosGaussWin a μ) (cosGaussWin1 a μ w) w := by
  have hf : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2))
      (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1))) w :=
    ((hasDerivAt_pow 2 w).const_mul (-a)).exp
  have hginner : HasDerivAt (fun w : ℝ => μ * w) μ w := by
    simpa using (hasDerivAt_id w).const_mul μ
  have hg : HasDerivAt (fun w : ℝ => Real.cos (μ * w)) (-Real.sin (μ * w) * μ) w := hginner.cos
  have hmul : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.cos (μ * w))
      (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1)) * Real.cos (μ * w)
        + Real.exp (-a * w ^ 2) * (-Real.sin (μ * w) * μ)) w := hf.mul hg
  have hcalc : Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1)) * Real.cos (μ * w)
      + Real.exp (-a * w ^ 2) * (-Real.sin (μ * w) * μ) = cosGaussWin1 a μ w := by
    rw [cosGaussWin1_apply]; ring
  have hfun : (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.cos (μ * w)) = cosGaussWin a μ := by
    funext w; rw [cosGaussWin_apply]
  rw [hcalc] at hmul
  rwa [hfun] at hmul

private lemma cosGaussWin1_hasDerivAt (a μ w : ℝ) :
    HasDerivAt (fun w : ℝ => cosGaussWin1 a μ w) (cosGaussWin2 a μ w) w := by
  have hf : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2))
      (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1))) w :=
    ((hasDerivAt_pow 2 w).const_mul (-a)).exp
  have hh1 : HasDerivAt (fun w : ℝ => -(2 * a * w)) (-(2 * a * 1)) w :=
    ((hasDerivAt_id w).const_mul (2 * a)).neg
  have hcosinner : HasDerivAt (fun w : ℝ => μ * w) μ w := by
    simpa using (hasDerivAt_id w).const_mul μ
  have hcos : HasDerivAt (fun w : ℝ => Real.cos (μ * w)) (-Real.sin (μ * w) * μ) w := hcosinner.cos
  have hsin : HasDerivAt (fun w : ℝ => Real.sin (μ * w)) (Real.cos (μ * w) * μ) w := hcosinner.sin
  have hterm1 : HasDerivAt (fun w : ℝ => -(2 * a * w) * Real.cos (μ * w))
      ((-(2 * a * 1)) * Real.cos (μ * w) + (-(2 * a * w)) * (-Real.sin (μ * w) * μ)) w :=
    hh1.mul hcos
  have hterm2 : HasDerivAt (fun w : ℝ => μ * Real.sin (μ * w)) (μ * (Real.cos (μ * w) * μ)) w :=
    hsin.const_mul μ
  have hh : HasDerivAt (fun w : ℝ => -(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w))
      (((-(2 * a * 1)) * Real.cos (μ * w) + (-(2 * a * w)) * (-Real.sin (μ * w) * μ))
        - μ * (Real.cos (μ * w) * μ)) w :=
    hterm1.sub hterm2
  have hmul : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2)
        * (-(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w)))
      (Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1))
          * (-(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w))
        + Real.exp (-a * w ^ 2)
          * (((-(2 * a * 1)) * Real.cos (μ * w) + (-(2 * a * w)) * (-Real.sin (μ * w) * μ))
            - μ * (Real.cos (μ * w) * μ))) w := hf.mul hh
  have hcalc : Real.exp (-a * w ^ 2) * (-a * (2 * w ^ 1))
        * (-(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w))
      + Real.exp (-a * w ^ 2)
        * (((-(2 * a * 1)) * Real.cos (μ * w) + (-(2 * a * w)) * (-Real.sin (μ * w) * μ))
          - μ * (Real.cos (μ * w) * μ))
      = cosGaussWin2 a μ w := by
    rw [cosGaussWin2_apply]; ring
  have hfun : (fun w : ℝ => Real.exp (-a * w ^ 2)
      * (-(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w)))
      = (fun w : ℝ => cosGaussWin1 a μ w) := by
    funext w; rw [cosGaussWin1_apply]
  rw [hcalc] at hmul
  rwa [hfun] at hmul

/-- Pointwise bound on `cosGaussWin` itself. -/
private lemma cosGaussWin_le (a μ w : ℝ) : |cosGaussWin a μ w| ≤ Real.exp (-a * w ^ 2) := by
  rw [cosGaussWin_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
      ≤ Real.exp (-a * w ^ 2) * 1 := by
        exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-a * w ^ 2) := mul_one _

/-- Pointwise bound on `cosGaussWin1`, linear-in-`|w|` envelope. -/
private lemma cosGaussWin1_le (a μ w : ℝ) (ha : 0 < a) :
    |cosGaussWin1 a μ w| ≤ Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|) := by
  rw [cosGaussWin1_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hrw : -(2 * a * w) * Real.cos (μ * w) - μ * Real.sin (μ * w)
      = -((2 * a * w) * Real.cos (μ * w)) + -(μ * Real.sin (μ * w)) := by ring
  rw [hrw]
  have hb1 : |(-((2 * a * w) * Real.cos (μ * w)))| ≤ 2 * a * |w| := by
    rw [abs_neg, abs_mul]
    calc |2 * a * w| * |Real.cos (μ * w)|
        ≤ |2 * a * w| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = 2 * a * |w| := by
          rw [mul_one, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * a)]
  have hb2 : |(-(μ * Real.sin (μ * w)))| ≤ |μ| := by
    rw [abs_neg, abs_mul]
    calc |μ| * |Real.sin (μ * w)|
        ≤ |μ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |μ| := mul_one _
  calc |(-((2 * a * w) * Real.cos (μ * w))) + (-(μ * Real.sin (μ * w)))|
      ≤ |(-((2 * a * w) * Real.cos (μ * w)))| + |(-(μ * Real.sin (μ * w)))| :=
        abs_add_le _ _
    _ ≤ 2 * a * |w| + |μ| := add_le_add hb1 hb2

/-- Pointwise bound on `cosGaussWin2`, quadratic-in-`|w|` envelope. -/
private lemma cosGaussWin2_le (a μ w : ℝ) (ha : 0 < a) :
    |cosGaussWin2 a μ w|
      ≤ Real.exp (-a * w ^ 2) * ((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|) := by
  rw [cosGaussWin2_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb1 : |(4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2) * Real.cos (μ * w)|
      ≤ 4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2 := by
    rw [abs_mul]
    calc |4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2| * |Real.cos (μ * w)|
        ≤ |4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2| := mul_one _
      _ ≤ 4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg w, sq_nonneg μ, sq_nonneg a, ha.le]
  have hb2 : |4 * a * μ * w * Real.sin (μ * w)| ≤ 4 * a * |μ| * |w| := by
    calc |4 * a * μ * w * Real.sin (μ * w)|
        = |4 * a * μ * w| * |Real.sin (μ * w)| := abs_mul _ _
      _ ≤ |4 * a * μ * w| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = 4 * a * |μ| * |w| := by
          rw [mul_one, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
            abs_of_pos ha]
  calc |(4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2) * Real.cos (μ * w)
        + 4 * a * μ * w * Real.sin (μ * w)|
      ≤ |(4 * a ^ 2 * w ^ 2 - 2 * a - μ ^ 2) * Real.cos (μ * w)|
          + |4 * a * μ * w * Real.sin (μ * w)| := abs_add_le _ _
    _ ≤ (4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w| := add_le_add hb1 hb2

/-! ## Stage 2 — the bump factor's derivative ladder (qualitative)

`Payment.mirrorBump x hx` has NO closed-form derivative (`ContDiffBump` is an
existence witness — Phase 11's corpus search, `KnifeConstruction.lean` lines
1730-1748). We only get: differentiability everywhere (from `ContDiff ℝ ⊤`,
`contDiff_infty_iff_deriv` applied twice, `GuinandWeil.mellinWindow_decay`'s
own idiom), and BOUNDEDNESS of `deriv (mirrorBump x hx)` / `deriv (deriv
(mirrorBump x hx))` from `IsCompact` + `Continuous`
(`Continuous.bounded_above_of_compact_support`) — they vanish outside
`tsupport (mirrorBump x hx)`, matching `mellinWindow_decay`'s `hzero`
argument reproduced here for the bump directly. -/

private lemma mirrorBump_hasDerivAt (x : ℝ) (hx : 1 < x) (w : ℝ) :
    HasDerivAt (Payment.mirrorBump x hx) (deriv (Payment.mirrorBump x hx) w) w := by
  have hdiff : Differentiable ℝ (Payment.mirrorBump x hx) :=
    (contDiff_infty_iff_deriv.mp (Payment.mirrorBump x hx).contDiff).1
  exact (hdiff w).hasDerivAt

private lemma mirrorBump_deriv_hasDerivAt (x : ℝ) (hx : 1 < x) (w : ℝ) :
    HasDerivAt (deriv (Payment.mirrorBump x hx))
      (deriv (deriv (Payment.mirrorBump x hx)) w) w := by
  have hdC : ContDiff ℝ (⊤ : ℕ∞) (deriv (Payment.mirrorBump x hx)) :=
    (contDiff_infty_iff_deriv.mp (Payment.mirrorBump x hx).contDiff).2
  have hdiff : Differentiable ℝ (deriv (Payment.mirrorBump x hx)) :=
    (contDiff_infty_iff_deriv.mp hdC).1
  exact (hdiff w).hasDerivAt

/-- Both derivatives of `mirrorBump` vanish outside its own compact support
(reproducing `GuinandWeil.mellinWindow_decay`'s `hzero` pattern). -/
private lemma mirrorBump_deriv_zero_outside (x : ℝ) (hx : 1 < x) :
    ∀ w : ℝ, w ∉ tsupport (Payment.mirrorBump x hx) →
      deriv (Payment.mirrorBump x hx) w = 0 ∧ deriv (deriv (Payment.mirrorBump x hx)) w = 0 := by
  have htdg : tsupport (deriv (Payment.mirrorBump x hx)) ⊆ tsupport (Payment.mirrorBump x hx) :=
    closure_minimal support_deriv_subset isClosed_closure
  intro w hw
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact hw (support_deriv_subset (Function.mem_support.mpr hne))
  · by_contra hne
    exact hw (htdg (support_deriv_subset (Function.mem_support.mpr hne)))

private lemma mirrorBump_deriv_hasCompactSupport (x : ℝ) (hx : 1 < x) :
    HasCompactSupport (deriv (Payment.mirrorBump x hx)) :=
  (Payment.mirrorBump x hx).hasCompactSupport.deriv

private lemma mirrorBump_deriv2_hasCompactSupport (x : ℝ) (hx : 1 < x) :
    HasCompactSupport (deriv (deriv (Payment.mirrorBump x hx))) :=
  (Payment.mirrorBump x hx).hasCompactSupport.deriv.deriv

/-- First-derivative bound (abstract constant, from compact support + continuity). -/
private lemma mirrorBump_deriv_bounded (x : ℝ) (hx : 1 < x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M := by
  have hdC : ContDiff ℝ (⊤ : ℕ∞) (deriv (Payment.mirrorBump x hx)) :=
    (contDiff_infty_iff_deriv.mp (Payment.mirrorBump x hx).contDiff).2
  obtain ⟨C, hC⟩ := hdC.continuous.bounded_above_of_compact_support
    (mirrorBump_deriv_hasCompactSupport x hx)
  have hC0 : (0 : ℝ) ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, hC0, fun w => by simpa [Real.norm_eq_abs] using hC w⟩

/-- Second-derivative bound (abstract constant, from compact support + continuity). -/
private lemma mirrorBump_deriv2_bounded (x : ℝ) (hx : 1 < x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M := by
  have hdC : ContDiff ℝ (⊤ : ℕ∞) (deriv (Payment.mirrorBump x hx)) :=
    (contDiff_infty_iff_deriv.mp (Payment.mirrorBump x hx).contDiff).2
  have hddC : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (Payment.mirrorBump x hx))) :=
    (contDiff_infty_iff_deriv.mp hdC).2
  obtain ⟨C, hC⟩ := hddC.continuous.bounded_above_of_compact_support
    (mirrorBump_deriv2_hasCompactSupport x hx)
  have hC0 : (0 : ℝ) ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, hC0, fun w => by simpa [Real.norm_eq_abs] using hC w⟩

/-- `|mirrorBump − 1| ≤ 1` pointwise (from `0 ≤ mirrorBump ≤ 1`). -/
private lemma mirrorBump_sub_one_le (x : ℝ) (hx : 1 < x) (w : ℝ) :
    |Payment.mirrorBump x hx w - 1| ≤ 1 := by
  rw [abs_le]
  have h1 := (Payment.mirrorBump x hx).le_one (x := w)
  have h0 := (Payment.mirrorBump x hx).nonneg (x := w)
  constructor <;> linarith

/-! ## Stage 3 — the amplitude `gTilde := cosGaussWin · (mirrorBump − 1)`
and its derivative ladder

`gTilde` is exactly Phase 8's `F`-integrand's real factor (`cosGaussWin a μ w
* (mirrorBump x hx w - 1)`, `KnifeConstruction.lean` line 1135), reproduced
here as a named `def` so its OWN two derivatives can be stated and bounded.
It is NOT compactly supported (the `mirrorBump − 1` factor is `0` inside
`rIn` but `−1` outside `rOut`), so the corpus reduction
(`MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`) is what
carries the IBP below (Stage 5), not `GuinandWeil.ibp_step`'s compact-support
route. -/

noncomputable def gTilde (a μ x : ℝ) (hx : 1 < x) : ℝ → ℝ :=
  fun w => cosGaussWin a μ w * (Payment.mirrorBump x hx w - 1)

theorem gTilde_apply (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    gTilde a μ x hx w = cosGaussWin a μ w * (Payment.mirrorBump x hx w - 1) := rfl

noncomputable def gTilde1 (a μ x : ℝ) (hx : 1 < x) : ℝ → ℝ :=
  fun w => cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)
    + cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w

theorem gTilde1_apply (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    gTilde1 a μ x hx w = cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)
      + cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w := rfl

noncomputable def gTilde2 (a μ x : ℝ) (hx : 1 < x) : ℝ → ℝ :=
  fun w => cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
    + 2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
    + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w

theorem gTilde2_apply (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    gTilde2 a μ x hx w = cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
      + 2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
      + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w := rfl

private lemma gTilde_hasDerivAt (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    HasDerivAt (gTilde a μ x hx) (gTilde1 a μ x hx w) w := by
  have hQ : HasDerivAt (cosGaussWin a μ) (cosGaussWin1 a μ w) w := cosGaussWin_hasDerivAt a μ w
  have hP : HasDerivAt (fun w : ℝ => Payment.mirrorBump x hx w - 1)
      (deriv (Payment.mirrorBump x hx) w) w := by
    have hP0 := (mirrorBump_hasDerivAt x hx w).sub (hasDerivAt_const w (1 : ℝ))
    have heq : deriv (Payment.mirrorBump x hx) w - 0 = deriv (Payment.mirrorBump x hx) w := by
      ring
    rwa [heq] at hP0
  have hmul : HasDerivAt (fun w : ℝ => cosGaussWin a μ w * (Payment.mirrorBump x hx w - 1))
      (cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)
        + cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w) w := hQ.mul hP
  exact hmul

private lemma gTilde1_hasDerivAt (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    HasDerivAt (gTilde1 a μ x hx) (gTilde2 a μ x hx w) w := by
  have hP : HasDerivAt (fun w : ℝ => Payment.mirrorBump x hx w - 1)
      (deriv (Payment.mirrorBump x hx) w) w := by
    have hP0 := (mirrorBump_hasDerivAt x hx w).sub (hasDerivAt_const w (1 : ℝ))
    have heq : deriv (Payment.mirrorBump x hx) w - 0 = deriv (Payment.mirrorBump x hx) w := by
      ring
    rwa [heq] at hP0
  have hP1 : HasDerivAt (deriv (Payment.mirrorBump x hx))
      (deriv (deriv (Payment.mirrorBump x hx)) w) w := mirrorBump_deriv_hasDerivAt x hx w
  have hQ1 : HasDerivAt (fun w : ℝ => cosGaussWin1 a μ w) (cosGaussWin2 a μ w) w :=
    cosGaussWin1_hasDerivAt a μ w
  have hQ : HasDerivAt (cosGaussWin a μ) (cosGaussWin1 a μ w) w := cosGaussWin_hasDerivAt a μ w
  have hA : HasDerivAt (fun w : ℝ => cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1))
      (cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
        + cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w) w := hQ1.mul hP
  have hB : HasDerivAt (fun w : ℝ => cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w)
      (cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
        + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w) w := hQ.mul hP1
  have hsum : HasDerivAt (fun w : ℝ => cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)
        + cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w)
      ((cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
          + cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w)
        + (cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
          + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w)) w := hA.add hB
  have hcalc : (cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
        + cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w)
      + (cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
        + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w)
      = gTilde2 a μ x hx w := by rw [gTilde2_apply]; ring
  rw [hcalc] at hsum
  exact hsum

/-- Pointwise Gaussian envelope for `gTilde`. -/
private lemma gTilde_le (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    |gTilde a μ x hx w| ≤ Real.exp (-a * w ^ 2) := by
  rw [gTilde_apply, abs_mul]
  calc |cosGaussWin a μ w| * |Payment.mirrorBump x hx w - 1|
      ≤ Real.exp (-a * w ^ 2) * 1 :=
        mul_le_mul (cosGaussWin_le a μ w) (mirrorBump_sub_one_le x hx w) (abs_nonneg _)
          (Real.exp_pos _).le
    _ = Real.exp (-a * w ^ 2) := mul_one _

/-- Pointwise Gaussian envelope for `gTilde1`, given the (abstract) bump
first-derivative bound `M1`. -/
private lemma gTilde1_le (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (M1 : ℝ)
    (hM1b : ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1) (w : ℝ) :
    |gTilde1 a μ x hx w| ≤ Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ| + M1) := by
  rw [gTilde1_apply]
  have h1 : |cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)|
      ≤ Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|) := by
    rw [abs_mul]
    calc |cosGaussWin1 a μ w| * |Payment.mirrorBump x hx w - 1|
        ≤ (Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|)) * 1 :=
          mul_le_mul (cosGaussWin1_le a μ w ha) (mirrorBump_sub_one_le x hx w)
            (abs_nonneg _) (by positivity)
      _ = Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|) := mul_one _
  have h2 : |cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w|
      ≤ Real.exp (-a * w ^ 2) * M1 := by
    rw [abs_mul]
    exact mul_le_mul (cosGaussWin_le a μ w) (hM1b w) (abs_nonneg _) (Real.exp_pos _).le
  calc |cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)
        + cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w|
      ≤ |cosGaussWin1 a μ w * (Payment.mirrorBump x hx w - 1)|
          + |cosGaussWin a μ w * deriv (Payment.mirrorBump x hx) w| := abs_add_le _ _
    _ ≤ Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|) + Real.exp (-a * w ^ 2) * M1 :=
        add_le_add h1 h2
    _ = Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ| + M1) := by ring

/-- Pointwise Gaussian envelope for `gTilde2`, given the (abstract) bump
first- and second-derivative bounds `M1, M2`. -/
private lemma gTilde2_le (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a)
    (M1 : ℝ) (hM1b : ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1)
    (M2 : ℝ) (hM2b : ∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M2) (w : ℝ) :
    |gTilde2 a μ x hx w|
      ≤ Real.exp (-a * w ^ 2) *
          (((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|)
            + 2 * M1 * (2 * a * |w| + |μ|) + M2) := by
  rw [gTilde2_apply]
  have h1 : |cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)|
      ≤ Real.exp (-a * w ^ 2) * ((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|) := by
    rw [abs_mul]
    calc |cosGaussWin2 a μ w| * |Payment.mirrorBump x hx w - 1|
        ≤ (Real.exp (-a * w ^ 2)
            * ((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|)) * 1 :=
          mul_le_mul (cosGaussWin2_le a μ w ha) (mirrorBump_sub_one_le x hx w)
            (abs_nonneg _) (by positivity)
      _ = Real.exp (-a * w ^ 2) * ((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|) :=
          mul_one _
  have h2 : |2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w|
      ≤ 2 * (Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|)) * M1 := by
    have hstep := mul_le_mul (cosGaussWin1_le a μ w ha) (hM1b w) (abs_nonneg _) (by positivity)
    calc |2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w|
        = 2 * (|cosGaussWin1 a μ w| * |deriv (Payment.mirrorBump x hx) w|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
      _ ≤ 2 * ((Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|)) * M1) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 2 * (Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|)) * M1 := by ring
  have h3 : |cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w|
      ≤ Real.exp (-a * w ^ 2) * M2 := by
    rw [abs_mul]
    exact mul_le_mul (cosGaussWin_le a μ w) (hM2b w) (abs_nonneg _) (Real.exp_pos _).le
  calc |cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
        + 2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
        + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w|
      ≤ |cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
          + 2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w|
        + |cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w| := abs_add_le _ _
    _ ≤ (|cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)|
          + |2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w|)
        + Real.exp (-a * w ^ 2) * M2 := add_le_add (abs_add_le _ _) h3
    _ ≤ (Real.exp (-a * w ^ 2) * ((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|)
          + 2 * (Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ|)) * M1)
        + Real.exp (-a * w ^ 2) * M2 := add_le_add (add_le_add h1 h2) (le_refl _)
    _ = Real.exp (-a * w ^ 2) *
          (((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|)
            + 2 * M1 * (2 * a * |w| + |μ|) + M2) := by ring

/-! ## Stage 4 — Gaussian domination, uniform over the closed strip

The only `ρ`-dependence in `gTilde_k(w) · exp(c·w)` (`c = ρ − ½`) is the
DRIFT factor `exp(c.re · w)` with `|c.re| ≤ ½` (since `ρ.re ∈ [0,1]`). The
"complete the square" bound `gauss_drift_le` folds this drift into a FIXED
(`c`-independent) Gaussian envelope `exp(1/(8a))·exp(-(a/2)w²)`, uniformly
over the whole strip — this is what makes the final constant `B`
ρ-independent (Plan point (e), the worst-case-weight route). -/

/-- Polynomial-times-Gaussian integrability, the reusable domination base
(`c₀ + c₁|w| + c₂w²) · exp(-bw²)` is integrable for `b > 0` — via
`integrable_exp_neg_mul_sq`, `integrable_mul_exp_neg_mul_sq`, and
`integrable_rpow_mul_exp_neg_mul_sq` (Mathlib `Gaussian/GaussianIntegral.lean`,
bridged from `rpow` to `pow` by `Real.rpow_natCast`). -/
private lemma poly2_gaussian_integrable (b : ℝ) (hb : 0 < b) (c0 c1 c2 : ℝ) :
    Integrable (fun w : ℝ => (c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-b * w ^ 2)) := by
  have h0 : Integrable (fun w : ℝ => Real.exp (-b * w ^ 2)) := integrable_exp_neg_mul_sq hb
  have h1 : Integrable (fun w : ℝ => |w| * Real.exp (-b * w ^ 2)) := by
    have hbase := (integrable_mul_exp_neg_mul_sq hb).abs
    refine hbase.congr (ae_of_all _ fun w => ?_)
    show |w * Real.exp (-b * w ^ 2)| = |w| * Real.exp (-b * w ^ 2)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : Integrable (fun w : ℝ => w ^ 2 * Real.exp (-b * w ^ 2)) := by
    have hr := integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num)
    refine hr.congr (ae_of_all _ fun w => ?_)
    show w ^ (2 : ℝ) * Real.exp (-b * w ^ 2) = w ^ 2 * Real.exp (-b * w ^ 2)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  have hsum : Integrable (fun w : ℝ => c0 * Real.exp (-b * w ^ 2)
      + c1 * (|w| * Real.exp (-b * w ^ 2)) + c2 * (w ^ 2 * Real.exp (-b * w ^ 2))) :=
    ((h0.const_mul c0).add (h1.const_mul c1)).add (h2.const_mul c2)
  refine hsum.congr (ae_of_all _ fun w => ?_)
  ring

/-- Completing the square: `exp(-a·w² + σ·w) ≤ exp(1/(8a))·exp(-(a/2)w²)` for
every `w`, uniformly over `|σ| ≤ ½`. The `4a²w²-8aσw+1 ≥ 0` reformulation
clears the division so `nlinarith` can close it from `sq_nonneg (2aw-2σ)`. -/
private lemma gauss_drift_le (a σ w : ℝ) (ha : 0 < a) (hσ : |σ| ≤ 1 / 2) :
    Real.exp (-a * w ^ 2 + σ * w) ≤ Real.exp (1 / (8 * a)) * Real.exp (-(a / 2) * w ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hσ2 : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp hσ).1 (abs_le.mp hσ).2
  have key : (0 : ℝ) ≤ 4 * a ^ 2 * w ^ 2 - 8 * a * σ * w + 1 := by
    nlinarith [sq_nonneg (2 * a * w - 2 * σ), hσ2]
  have h8a : (0 : ℝ) < 8 * a := by positivity
  have hdiv : (0 : ℝ) ≤ (4 * a ^ 2 * w ^ 2 - 8 * a * σ * w + 1) / (8 * a) := div_nonneg key h8a.le
  have hexpand : (1 / (8 * a) + -(a / 2) * w ^ 2) - (-a * w ^ 2 + σ * w)
      = (4 * a ^ 2 * w ^ 2 - 8 * a * σ * w + 1) / (8 * a) := by
    field_simp
    ring
  rw [← hexpand] at hdiv
  linarith [hdiv]

/-- **The reusable IBP-integrability bridge**: given a real `F` continuous
with a `poly2 · Gaussian` envelope, `F(w)·e^{cw}` is integrable for every
complex `c` with `|Re c| ≤ ½`, and its integral's norm is bounded by a
`c`-INDEPENDENT (unevaluated) integral — the `GuinandWeil.mellinWindow_decay`
idiom (`C := 2∫‖h‖+2∫‖h2‖`, not a numeral). -/
private lemma cexp_norm_integral_le_of_poly_bound (F : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (c0 c1 c2 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hFcont : Continuous F)
    (hFbound : ∀ w : ℝ, |F w| ≤ Real.exp (-a * w ^ 2) * (c0 + c1 * |w| + c2 * w ^ 2))
    (c : ℂ) (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (F w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (F w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a))
            * ∫ w : ℝ, (c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
  have hdomBase : Integrable
      (fun w : ℝ => (c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) :=
    poly2_gaussian_integrable (a / 2) (by positivity) c0 c1 c2
  have hdom : Integrable (fun w : ℝ =>
      Real.exp (1 / (8 * a)) * ((c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2))) :=
    hdomBase.const_mul _
  have hpolynonneg : ∀ w : ℝ, (0 : ℝ) ≤ c0 + c1 * |w| + c2 * w ^ 2 := fun w => by positivity
  have hptbound : ∀ w : ℝ, ‖(F w : ℂ) * Complex.exp (c * (w : ℂ))‖
      ≤ Real.exp (1 / (8 * a)) * ((c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) := by
    intro w
    have hnorm : ‖(F w : ℂ) * Complex.exp (c * (w : ℂ))‖ = |F w| * Real.exp (c.re * w) := by
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      congr 2
      simp [Complex.mul_re]
    rw [hnorm]
    calc |F w| * Real.exp (c.re * w)
        ≤ (Real.exp (-a * w ^ 2) * (c0 + c1 * |w| + c2 * w ^ 2)) * Real.exp (c.re * w) :=
          mul_le_mul_of_nonneg_right (hFbound w) (Real.exp_pos _).le
      _ = (c0 + c1 * |w| + c2 * w ^ 2) * (Real.exp (-a * w ^ 2) * Real.exp (c.re * w)) := by ring
      _ = (c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-a * w ^ 2 + c.re * w) := by rw [Real.exp_add]
      _ ≤ (c0 + c1 * |w| + c2 * w ^ 2)
            * (Real.exp (1 / (8 * a)) * Real.exp (-(a / 2) * w ^ 2)) :=
          mul_le_mul_of_nonneg_left (gauss_drift_le a c.re w ha hσ) (hpolynonneg w)
      _ = Real.exp (1 / (8 * a)) * ((c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) := by
          ring
  have hmeas : AEStronglyMeasurable (fun w : ℝ => (F w : ℂ) * Complex.exp (c * (w : ℂ))) volume :=
    ((Complex.continuous_ofReal.comp hFcont).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hint : Integrable (fun w : ℝ => (F w : ℂ) * Complex.exp (c * (w : ℂ))) :=
    hdom.mono' hmeas (ae_of_all _ hptbound)
  refine ⟨hint, ?_⟩
  calc ‖∫ w : ℝ, (F w : ℂ) * Complex.exp (c * (w : ℂ))‖
      ≤ ∫ w : ℝ, ‖(F w : ℂ) * Complex.exp (c * (w : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ, Real.exp (1 / (8 * a))
          * ((c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) :=
        integral_mono hint.norm hdom hptbound
    _ = Real.exp (1 / (8 * a))
          * ∫ w : ℝ, (c0 + c1 * |w| + c2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2) :=
        integral_const_mul _ _

/-- `gTilde`'s continuity (from its own `HasDerivAt`). -/
private lemma gTilde_continuous (a μ x : ℝ) (hx : 1 < x) : Continuous (gTilde a μ x hx) :=
  continuous_iff_continuousAt.mpr (fun w => (gTilde_hasDerivAt a μ x hx w).continuousAt)

/-- `gTilde1`'s continuity (from its own `HasDerivAt`). -/
private lemma gTilde1_continuous (a μ x : ℝ) (hx : 1 < x) :
    Continuous (gTilde1 a μ x hx) :=
  continuous_iff_continuousAt.mpr (fun w => (gTilde1_hasDerivAt a μ x hx w).continuousAt)

/-- `gTilde2`'s continuity (built directly from its continuous pieces — it is
never differentiated again, so there is no `HasDerivAt`-based shortcut). -/
private lemma gTilde2_continuous (a μ x : ℝ) (hx : 1 < x) :
    Continuous (gTilde2 a μ x hx) := by
  have hQcont : Continuous (cosGaussWin a μ) :=
    continuous_iff_continuousAt.mpr (fun w => (cosGaussWin_hasDerivAt a μ w).continuousAt)
  have hQ1cont : Continuous (fun w : ℝ => cosGaussWin1 a μ w) :=
    continuous_iff_continuousAt.mpr (fun w => (cosGaussWin1_hasDerivAt a μ w).continuousAt)
  have hQ2cont : Continuous (fun w : ℝ => cosGaussWin2 a μ w) := by
    simp only [cosGaussWin2_apply]
    fun_prop
  have hPcont : Continuous (fun w : ℝ => Payment.mirrorBump x hx w - 1) :=
    (Payment.mirrorBump x hx).continuous.sub continuous_const
  have hP1cont : Continuous (deriv (Payment.mirrorBump x hx)) :=
    (contDiff_infty_iff_deriv.mp (Payment.mirrorBump x hx).contDiff).2.continuous
  have hP2cont : Continuous (deriv (deriv (Payment.mirrorBump x hx))) :=
    (contDiff_infty_iff_deriv.mp
        (contDiff_infty_iff_deriv.mp (Payment.mirrorBump x hx).contDiff).2).2.continuous
  have heq : gTilde2 a μ x hx = fun w => cosGaussWin2 a μ w * (Payment.mirrorBump x hx w - 1)
      + 2 * cosGaussWin1 a μ w * deriv (Payment.mirrorBump x hx) w
      + cosGaussWin a μ w * deriv (deriv (Payment.mirrorBump x hx)) w := rfl
  rw [heq]
  exact ((hQ2cont.mul hPcont).add
    ((continuous_const.mul hQ1cont).mul hP1cont)).add (hQcont.mul hP2cont)

/-- `gTilde(w)·e^{cw}` is integrable for every `|Re c| ≤ ½`, with a
`c`-independent (worst-case) integral bound. -/
private lemma gTilde_cexp_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (c : ℂ)
    (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (gTilde a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a)) * ∫ w : ℝ, (1 + 0 * |w| + 0 * w ^ 2) * Real.exp (-(a/2)*w^2) := by
  refine cexp_norm_integral_le_of_poly_bound (gTilde a μ x hx) a ha 1 0 0
    (by norm_num) le_rfl le_rfl (gTilde_continuous a μ x hx) (fun w => ?_) c hσ
  simpa using gTilde_le a μ x hx w

/-- `gTilde1(w)·e^{cw}` is integrable for every `|Re c| ≤ ½`, given a first
bump-derivative bound `M1`, with a `c`-independent integral bound. -/
private lemma gTilde1_cexp_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (M1 : ℝ) (hM1 : 0 ≤ M1)
    (hM1b : ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1) (c : ℂ) (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (gTilde1 a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (gTilde1 a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a))
            * ∫ w : ℝ, ((|μ| + M1) + (2 * a) * |w| + 0 * w ^ 2) * Real.exp (-(a/2)*w^2) := by
  refine cexp_norm_integral_le_of_poly_bound (gTilde1 a μ x hx) a ha (|μ| + M1) (2 * a) 0
    (by positivity) (by positivity) le_rfl (gTilde1_continuous a μ x hx) (fun w => ?_) c hσ
  have h := gTilde1_le a μ x hx ha M1 hM1b w
  calc |gTilde1 a μ x hx w| ≤ Real.exp (-a * w ^ 2) * (2 * a * |w| + |μ| + M1) := h
    _ = Real.exp (-a * w ^ 2) * ((|μ| + M1) + 2 * a * |w| + 0 * w ^ 2) := by ring

/-- `gTilde2(w)·e^{cw}` is integrable for every `|Re c| ≤ ½`, given bump
first- and second-derivative bounds `M1, M2`, with a `c`-independent integral
bound. -/
private lemma gTilde2_cexp_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a)
    (M1 : ℝ) (hM1 : 0 ≤ M1) (hM1b : ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1)
    (M2 : ℝ) (hM2 : 0 ≤ M2) (hM2b : ∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M2)
    (c : ℂ) (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (gTilde2 a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a))
            * ∫ w : ℝ, ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2)
                + (4 * a * |μ| + 4 * a * M1) * |w| + (4 * a ^ 2) * w ^ 2)
                  * Real.exp (-(a/2)*w^2) := by
  refine cexp_norm_integral_le_of_poly_bound (gTilde2 a μ x hx) a ha
    (2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) (4 * a * |μ| + 4 * a * M1) (4 * a ^ 2)
    (by positivity) (by positivity) (by positivity) (gTilde2_continuous a μ x hx)
    (fun w => ?_) c hσ
  have h := gTilde2_le a μ x hx ha M1 hM1b M2 hM2b w
  calc |gTilde2 a μ x hx w|
      ≤ Real.exp (-a * w ^ 2) *
          (((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|)
            + 2 * M1 * (2 * a * |w| + |μ|) + M2) := h
    _ = Real.exp (-a * w ^ 2) * ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2)
          + (4 * a * |μ| + 4 * a * M1) * |w| + 4 * a ^ 2 * w ^ 2) := by ring

/-! ## Stage 5 — the IBP core (the corpus reduction)

`ibp_step_integrable` reproduces `GuinandWeil.ibp_step`'s PATTERN, replacing
its `HasCompactSupport` hypotheses (unavailable here — `gTilde` decays but is
not compactly supported) by the three plain integrability hypotheses of
`MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`
(`Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean:1233`) — the corpus
reduction named and verified usable by the prior session (Phase 11). -/

private lemma ibp_step_integrable (F F' : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFv' : Integrable (fun w : ℝ => F w * Complex.exp (c * (w : ℂ))))
    (hF'v : Integrable (fun w : ℝ => F' w * (Complex.exp (c * (w : ℂ)) / c)))
    (hFv : Integrable (fun w : ℝ => F w * (Complex.exp (c * (w : ℂ)) / c))) :
    (∫ w : ℝ, F w * Complex.exp (c * (w : ℂ)))
      = -(1 / c) * ∫ w : ℝ, F' w * Complex.exp (c * (w : ℂ)) := by
  set v : ℝ → ℂ := fun w => Complex.exp (c * (w : ℂ)) / c with hvdef
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp (c * (w : ℂ))) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using h1.const_mul c
    have hdiv := (hinner.cexp).div_const c
    rwa [mul_div_assoc, div_self hc, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp (c * (w : ℂ))) := hFv'
  have int2 : Integrable (fun w : ℝ => F' w * v w) := hF'v
  have int3 : Integrable (fun w : ℝ => F w * v w) := hFv
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / c) * ∫ w : ℝ, F' w * Complex.exp (c * (w : ℂ)) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / c) * (F' w * Complex.exp (c * (w : ℂ))) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-! ## Stage 6 — assembly: the difference as a single integral, the double
IBP, and the two-regime height bound -/

/-- **Phase 8's isolation, re-derived** (the `mellinWindow_detunedWindow_cutoff_bound`
proof's `hDG`, not itself exported): the cutoff error is exactly the single
integral of `gTilde(w)·e^{(ρ-½)w}`. -/
private lemma detunedWindow_cosGaussWin_diff_eq (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (ρ : ℂ) :
    mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ
      = ∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
  have hG0int : Integrable
      (fun w : ℝ => (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    have hpt : ∀ w : ℝ, (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        = (1 / 2) * ((Real.exp (-a * w ^ 2) : ℂ)
              * Complex.exp ((ρ - 1 / 2 + μ * Complex.I) * (w : ℂ)))
          + (1 / 2) * ((Real.exp (-a * w ^ 2) : ℂ)
              * Complex.exp ((ρ - 1 / 2 - μ * Complex.I) * (w : ℂ))) := by
      intro w
      rw [cosGaussWin_apply]
      have e1 : Complex.exp ((ρ - 1 / 2 + (μ : ℂ) * Complex.I) * (w : ℂ))
          = Complex.exp ((ρ - 1 / 2) * (w : ℂ)) * Complex.exp (((μ * w : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp ((ρ - 1 / 2 - (μ : ℂ) * Complex.I) * (w : ℂ))
          = Complex.exp ((ρ - 1 / 2) * (w : ℂ)) * Complex.exp (-((μ * w : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, e1, e2]
      ring
    refine Integrable.congr ?_ (ae_of_all _ (fun w => (hpt w).symm))
    exact ((integrable_gaussChar a ha (ρ - 1 / 2 + μ * Complex.I)).const_mul _).add
      ((integrable_gaussChar a ha (ρ - 1 / 2 - μ * Complex.I)).const_mul _)
  have hDint : Integrable
      (fun w : ℝ => (detunedWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    have hcont : Continuous
        (fun w : ℝ => (detunedWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) :=
      (Complex.continuous_ofReal.comp (detunedWindow_isWindow a μ x hx).smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hgcs : HasCompactSupport (detunedWindow a μ x hx) := by
      show HasCompactSupport (fun w => cosGaussWin a μ w * Payment.mirrorBump x hx w)
      exact HasCompactSupport.mul_left (Payment.mirrorBump x hx).hasCompactSupport
    have hcs : HasCompactSupport
        (fun w : ℝ => (detunedWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) :=
      HasCompactSupport.mul_right (hgcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hFeq : ∀ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
      = (detunedWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        - (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
    intro w
    rw [gTilde_apply, detunedWindow_apply, ← sub_mul]
    congr 1
    push_cast
    ring
  have hD' : mellinWindow (detunedWindow a μ x hx) ρ
      = ∫ w, (detunedWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := rfl
  have hG' : mellinWindow (cosGaussWin a μ) ρ
      = ∫ w, (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := rfl
  rw [hD', hG', ← integral_sub hDint hG0int]
  exact integral_congr_ae (ae_of_all _ (fun w => (hFeq w).symm))

/-- Pure real-inequality helper (isolated, tiny context, so `nlinarith` stays
fast): `E/t ≤ 2E/(1+t)` for `E ≥ 0` and `t > 1` — the `‖c‖⁻² ≤ 2/(1+γ²)`
cross-multiplication step, factored out of the main proof's large context. -/
private lemma div_bound_helper (E t : ℝ) (hE : 0 ≤ E) (ht : 1 < t) :
    E / t ≤ 2 * E / (1 + t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hE (by linarith : (0 : ℝ) ≤ t - 1)]

/-- **Stage T2 (statement fixed, ledger 2026-07-10 "continued 15"):** at
fixed width `a`, frequency `μ`, and level `x`, the cutoff error between
the detuned window's Mellin transform and the pure Gaussian-cosine's is
bounded with quadratic HEIGHT decay, uniformly over the closed critical
strip. The oscillation is exploited (double IBP); the constant `B` may
depend on `a, μ, x` in any way but NOT on `ρ`. -/
theorem cutoff_error_height_decay (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : ℂ, ρ.re ∈ Set.Icc (0 : ℝ) 1 →
      ‖mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖
        ≤ B / (1 + ρ.im ^ 2) := by
  obtain ⟨M1, hM1, hM1b⟩ := mirrorBump_deriv_bounded x hx
  obtain ⟨M2, hM2, hM2b⟩ := mirrorBump_deriv2_bounded x hx
  have hI0nonneg : (0 : ℝ) ≤ ∫ w : ℝ, (1 + 0 * |w| + 0 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2) :=
    integral_nonneg (fun w => by positivity)
  have hI2nonneg : (0 : ℝ) ≤ ∫ w : ℝ, ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2)
      + (4 * a * |μ| + 4 * a * M1) * |w| + 4 * a ^ 2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2) :=
    integral_nonneg (fun w => by positivity)
  set E0 : ℝ := Real.exp (1 / (8 * a))
    * ∫ w : ℝ, (1 + 0 * |w| + 0 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2) with hE0def
  set E2 : ℝ := Real.exp (1 / (8 * a))
    * ∫ w : ℝ, ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2)
      + (4 * a * |μ| + 4 * a * M1) * |w| + 4 * a ^ 2 * w ^ 2) * Real.exp (-(a / 2) * w ^ 2)
    with hE2def
  have hE0nonneg : (0 : ℝ) ≤ E0 := mul_nonneg (Real.exp_pos _).le hI0nonneg
  have hE2nonneg : (0 : ℝ) ≤ E2 := mul_nonneg (Real.exp_pos _).le hI2nonneg
  refine ⟨2 * E0 + 2 * E2, by linarith, fun ρ hρ => ?_⟩
  have hbase := detunedWindow_cosGaussWin_diff_eq a μ x hx ha ρ
  rw [hbase]
  have hσ : |(ρ - 1 / 2 : ℂ).re| ≤ 1 / 2 := by
    have h12 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hcre : (ρ - 1 / 2 : ℂ).re = ρ.re - 1 / 2 := by
      rw [Complex.sub_re, h12, Complex.ofReal_re]
    rw [hcre, abs_le]
    obtain ⟨h1, h2⟩ := hρ
    constructor <;> linarith
  have hcim : (ρ - 1 / 2 : ℂ).im = ρ.im := by
    have h12 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [Complex.sub_im, h12, Complex.ofReal_im, sub_zero]
  by_cases hγ : |ρ.im| ≤ 1
  · -- flat regime: crude triangle bound, |γ| ≤ 1 makes it beat B/(1+γ²)
    have hflat := (gTilde_cexp_bound a μ x hx ha (ρ - 1 / 2) hσ).2
    have h2 : 1 + ρ.im ^ 2 ≤ 2 := by
      have hb := sq_le_sq' (abs_le.mp hγ).1 (abs_le.mp hγ).2
      rw [one_pow] at hb
      linarith [hb]
    have hXnonneg : (0 : ℝ) ≤
        ‖∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := norm_nonneg _
    rw [le_div_iff₀ (by nlinarith [sq_nonneg ρ.im] : (0 : ℝ) < 1 + ρ.im ^ 2)]
    have hkey := mul_le_mul hflat h2 (by linarith [sq_nonneg ρ.im] : (0 : ℝ) ≤ 1 + ρ.im ^ 2)
      hE0nonneg
    rw [← hE0def] at hkey
    linarith [hkey, hE2nonneg]
  · -- decaying regime: double IBP against the oscillatory character
    push_neg at hγ
    have hγ2 : 1 < ρ.im ^ 2 := by
      by_cases h : 0 ≤ ρ.im
      · rw [abs_of_nonneg h] at hγ; nlinarith [hγ]
      · push_neg at h
        rw [abs_of_neg h] at hγ; nlinarith [hγ]
    have hcbound : |ρ.im| ≤ ‖(ρ - 1 / 2 : ℂ)‖ := hcim ▸ Complex.abs_im_le_norm (ρ - 1 / 2 : ℂ)
    have hcpos : (1 : ℝ) < ‖(ρ - 1 / 2 : ℂ)‖ := lt_of_lt_of_le hγ hcbound
    have hcne : (ρ - 1 / 2 : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hcpos
      linarith
    have hFhd : ∀ w : ℝ,
        HasDerivAt (fun w : ℝ => ((gTilde a μ x hx w : ℝ) : ℂ)) ((gTilde1 a μ x hx w : ℝ) : ℂ) w :=
      fun w => (gTilde_hasDerivAt a μ x hx w).ofReal_comp
    have hF1hd : ∀ w : ℝ,
        HasDerivAt (fun w : ℝ => ((gTilde1 a μ x hx w : ℝ) : ℂ)) ((gTilde2 a μ x hx w : ℝ) : ℂ) w :=
      fun w => (gTilde1_hasDerivAt a μ x hx w).ofReal_comp
    have hG0 := gTilde_cexp_bound a μ x hx ha (ρ - 1 / 2) hσ
    have hG1 := gTilde1_cexp_bound a μ x hx ha M1 hM1 hM1b (ρ - 1 / 2) hσ
    have hG2 := gTilde2_cexp_bound a μ x hx ha M1 hM1 hM1b M2 hM2 hM2b (ρ - 1 / 2) hσ
    have hG0v : Integrable (fun w : ℝ =>
        (gTilde a μ x hx w : ℂ) * (Complex.exp ((ρ - 1 / 2) * (w : ℂ)) / (ρ - 1 / 2))) := by
      have hbase' := hG0.1.const_mul (1 / (ρ - 1 / 2))
      refine hbase'.congr (ae_of_all _ fun w => ?_)
      ring
    have hG1v : Integrable (fun w : ℝ =>
        (gTilde1 a μ x hx w : ℂ) * (Complex.exp ((ρ - 1 / 2) * (w : ℂ)) / (ρ - 1 / 2))) := by
      have hbase' := hG1.1.const_mul (1 / (ρ - 1 / 2))
      refine hbase'.congr (ae_of_all _ fun w => ?_)
      ring
    have hG2v : Integrable (fun w : ℝ =>
        (gTilde2 a μ x hx w : ℂ) * (Complex.exp ((ρ - 1 / 2) * (w : ℂ)) / (ρ - 1 / 2))) := by
      have hbase' := hG2.1.const_mul (1 / (ρ - 1 / 2))
      refine hbase'.congr (ae_of_all _ fun w => ?_)
      ring
    have hibp1 : (∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = -(1 / (ρ - 1 / 2))
          * ∫ w : ℝ, (gTilde1 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ibp_step_integrable (fun w => ((gTilde a μ x hx w : ℝ) : ℂ))
        (fun w => ((gTilde1 a μ x hx w : ℝ) : ℂ)) (ρ - 1 / 2) hcne hFhd hG0.1 hG1v hG0v
    have hibp2 : (∫ w : ℝ, (gTilde1 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = -(1 / (ρ - 1 / 2))
          * ∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ibp_step_integrable (fun w => ((gTilde1 a μ x hx w : ℝ) : ℂ))
        (fun w => ((gTilde2 a μ x hx w : ℝ) : ℂ)) (ρ - 1 / 2) hcne hF1hd hG1.1 hG2v hG1v
    have halg : ∀ Y : ℂ, -(1 / (ρ - 1 / 2)) * (-(1 / (ρ - 1 / 2)) * Y) = (1 / (ρ - 1 / 2) ^ 2) * Y := by
      intro Y
      field_simp
    have hcombine : (∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = (1 / (ρ - 1 / 2) ^ 2)
          * ∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
      rw [hibp1, hibp2, halg]
    have hnc2 : ‖(1 / (ρ - 1 / 2) ^ 2 : ℂ)‖ = 1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 := by
      rw [norm_div, norm_one, norm_pow]
    have hnormbound : ‖∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
        = (1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2)
          * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := by
      rw [hcombine, norm_mul, hnc2]
    have hcsq : ρ.im ^ 2 ≤ ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 := by
      have h0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
      nlinarith [hcbound, h0, norm_nonneg (ρ - 1 / 2 : ℂ), sq_abs ρ.im]
    have hcnorm_pos : (0 : ℝ) < ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 := by nlinarith [hcpos]
    have hinv_le : (1 : ℝ) / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 ≤ 1 / ρ.im ^ 2 :=
      one_div_le_one_div_of_le (by linarith [hγ2]) hcsq
    rw [hnormbound]
    have hstep1 : (1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2)
        * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
        ≤ (1 / ρ.im ^ 2) * E2 := by
      have hgnn : (0 : ℝ) ≤ 1 / ρ.im ^ 2 := by positivity
      calc (1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2)
              * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
          ≤ (1 / ρ.im ^ 2)
              * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := by
            apply mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
        _ ≤ (1 / ρ.im ^ 2) * E2 := by
            apply mul_le_mul_of_nonneg_left _ hgnn
            rw [hE2def]; exact hG2.2
    have hstep2 : (1 / ρ.im ^ 2) * E2 ≤ 2 * E2 / (1 + ρ.im ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_bound_helper E2 (ρ.im ^ 2) hE2nonneg hγ2
    have hstep3 : 2 * E2 / (1 + ρ.im ^ 2) ≤ (2 * E0 + 2 * E2) / (1 + ρ.im ^ 2) := by
      gcongr
      linarith [hE0nonneg]
    linarith [hstep1, hstep2, hstep3]

/-! ## Stage 7 — T2R: the support-restricted rate (ledger 2026-07-11)

`gTilde := cosGaussWin · (mirrorBump − 1)` is IDENTICALLY ZERO on the bump's
own plateau `Metric.ball 0 rIn` (`Payment.mirrorBump x hx w = 1` there, by
construction — `ContDiffBump.one_of_mem_closedBall`); since `mirrorBump` is
LOCALLY CONSTANT (`≡ 1`) on that open ball, both of its derivatives also
vanish there (`ContDiffBump.eventuallyEq_one_of_mem_ball` +
`Filter.EventuallyEq.deriv_eq`, applied twice for the second derivative).
Consequently `gTilde` and `gTilde2` ALL vanish on `|w| < rIn`
(`rIn = (Payment.mirrorBump x hx).rIn = log x / 2 − min(log x / 4, 3/20)`,
`x`-dependent only — the bump's inner radius, independent of `a, μ`). This
lets the IBP bound integrate only over the Gaussian TAIL `|w| ≥ rIn`,
exposing the cutoff constant's explicit `a`-rate: `exp(1/(8a))` (the
drift-completion envelope, unchanged) times a CLOSED-FORM polynomial in
`(a, μ, M1, M2)`, times the `rIn`-restricted tail integral. -/

/-- `mirrorBump`'s first derivative vanishes on its own inner ball (it is
locally constant `≡ 1` there). -/
private lemma mirrorBump_deriv_eqOn_ball (x : ℝ) (hx : 1 < x) :
    Set.EqOn (deriv (Payment.mirrorBump x hx)) (fun _ : ℝ => (0 : ℝ))
      (Metric.ball (0 : ℝ) (Payment.mirrorBump x hx).rIn) := by
  intro w hw
  have heq : Payment.mirrorBump x hx =ᶠ[nhds w] (1 : ℝ → ℝ) :=
    (Payment.mirrorBump x hx).eventuallyEq_one_of_mem_ball hw
  have hd := heq.deriv_eq
  simpa using hd

/-- `mirrorBump`'s second derivative also vanishes on the inner ball. -/
private lemma mirrorBump_deriv2_eqOn_ball (x : ℝ) (hx : 1 < x) :
    Set.EqOn (deriv (deriv (Payment.mirrorBump x hx))) (fun _ : ℝ => (0 : ℝ))
      (Metric.ball (0 : ℝ) (Payment.mirrorBump x hx).rIn) := by
  intro w hw
  have hmem : Metric.ball (0 : ℝ) (Payment.mirrorBump x hx).rIn ∈ nhds w :=
    Metric.isOpen_ball.mem_nhds hw
  have heq : deriv (Payment.mirrorBump x hx) =ᶠ[nhds w] (fun _ : ℝ => (0 : ℝ)) :=
    (mirrorBump_deriv_eqOn_ball x hx).eventuallyEq_of_mem hmem
  have hd := heq.deriv_eq
  simpa using hd

/-- `gTilde` vanishes on the bump's inner ball. -/
private lemma gTilde_eq_zero_of_mem_ball (a μ x : ℝ) (hx : 1 < x) (w : ℝ)
    (hw : w ∈ Metric.ball (0 : ℝ) (Payment.mirrorBump x hx).rIn) :
    gTilde a μ x hx w = 0 := by
  rw [gTilde_apply,
    (Payment.mirrorBump x hx).one_of_mem_closedBall (Metric.ball_subset_closedBall hw),
    sub_self, mul_zero]

/-- `gTilde2` vanishes on the bump's inner ball (all three summands do). -/
private lemma gTilde2_eq_zero_of_mem_ball (a μ x : ℝ) (hx : 1 < x) (w : ℝ)
    (hw : w ∈ Metric.ball (0 : ℝ) (Payment.mirrorBump x hx).rIn) :
    gTilde2 a μ x hx w = 0 := by
  rw [gTilde2_apply,
    (Payment.mirrorBump x hx).one_of_mem_closedBall (Metric.ball_subset_closedBall hw),
    mirrorBump_deriv_eqOn_ball x hx hw, mirrorBump_deriv2_eqOn_ball x hx hw]
  ring

/-- The IBP bridge, support-restricted version: same conclusion shape as
`cexp_norm_integral_le_of_poly_bound`, but with `F` vanishing on `|w| < r`
and the envelope in the single-constant form `C·(1+|w|+w²)`, so the
resulting tail integral is genuinely restricted to `{w | r ≤ |w|}`. -/
private lemma cexp_norm_integral_le_of_poly_bound_supp (F : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (r : ℝ) (C : ℝ) (hC : 0 ≤ C) (hFcont : Continuous F)
    (hFzero : ∀ w : ℝ, |w| < r → F w = 0)
    (hFbound : ∀ w : ℝ, |F w| ≤ Real.exp (-a * w ^ 2) * (C * (1 + |w| + w ^ 2)))
    (c : ℂ) (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (F w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (F w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a)) * C
            * ∫ w in {w : ℝ | r ≤ |w|}, (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
  have hmeasSet : MeasurableSet {w : ℝ | r ≤ |w|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hbase : Integrable (fun w : ℝ => (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) := by
    have h := poly2_gaussian_integrable (a / 2) (by positivity) 1 1 1
    refine h.congr (ae_of_all _ fun w => ?_); ring
  have hdomInd : Integrable
      (Set.indicator {w : ℝ | r ≤ |w|}
        (fun w : ℝ => (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2))) :=
    hbase.indicator hmeasSet
  have hdom : Integrable (fun w : ℝ => Real.exp (1 / (8 * a)) *
      (C * (Set.indicator {w : ℝ | r ≤ |w|}
        (fun w : ℝ => (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) w))) :=
    (hdomInd.const_mul C).const_mul (Real.exp (1 / (8 * a)))
  have hpolynonneg : ∀ w : ℝ, (0 : ℝ) ≤ 1 + |w| + w ^ 2 := fun w => by positivity
  have hptbound : ∀ w : ℝ, ‖(F w : ℂ) * Complex.exp (c * (w : ℂ))‖
      ≤ Real.exp (1 / (8 * a)) *
          (C * (Set.indicator {w : ℝ | r ≤ |w|}
            (fun w : ℝ => (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) w)) := by
    intro w
    have hnorm : ‖(F w : ℂ) * Complex.exp (c * (w : ℂ))‖ = |F w| * Real.exp (c.re * w) := by
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      congr 2
      simp [Complex.mul_re]
    rw [hnorm]
    by_cases hcase : r ≤ |w|
    · have hmem : w ∈ {w : ℝ | r ≤ |w|} := hcase
      rw [Set.indicator_of_mem hmem]
      calc |F w| * Real.exp (c.re * w)
          ≤ (Real.exp (-a * w ^ 2) * (C * (1 + |w| + w ^ 2))) * Real.exp (c.re * w) :=
            mul_le_mul_of_nonneg_right (hFbound w) (Real.exp_pos _).le
        _ = (C * (1 + |w| + w ^ 2)) * (Real.exp (-a * w ^ 2) * Real.exp (c.re * w)) := by ring
        _ = (C * (1 + |w| + w ^ 2)) * Real.exp (-a * w ^ 2 + c.re * w) := by rw [Real.exp_add]
        _ ≤ (C * (1 + |w| + w ^ 2)) * (Real.exp (1 / (8 * a)) * Real.exp (-(a / 2) * w ^ 2)) :=
            mul_le_mul_of_nonneg_left (gauss_drift_le a c.re w ha hσ)
              (mul_nonneg hC (hpolynonneg w))
        _ = Real.exp (1 / (8 * a)) *
              (C * ((1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2))) := by ring
    · push_neg at hcase
      have hmemnot : w ∉ {w : ℝ | r ≤ |w|} := not_le.mpr hcase
      rw [Set.indicator_of_notMem hmemnot, hFzero w hcase]
      simp
  have hmeas : AEStronglyMeasurable (fun w : ℝ => (F w : ℂ) * Complex.exp (c * (w : ℂ))) volume :=
    ((Complex.continuous_ofReal.comp hFcont).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hint : Integrable (fun w : ℝ => (F w : ℂ) * Complex.exp (c * (w : ℂ))) :=
    hdom.mono' hmeas (ae_of_all _ hptbound)
  refine ⟨hint, ?_⟩
  calc ‖∫ w : ℝ, (F w : ℂ) * Complex.exp (c * (w : ℂ))‖
      ≤ ∫ w : ℝ, ‖(F w : ℂ) * Complex.exp (c * (w : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ, Real.exp (1 / (8 * a)) *
          (C * (Set.indicator {w : ℝ | r ≤ |w|}
            (fun w : ℝ => (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) w)) :=
        integral_mono hint.norm hdom hptbound
    _ = Real.exp (1 / (8 * a)) * C
          * ∫ w : ℝ, (Set.indicator {w : ℝ | r ≤ |w|}
              (fun w : ℝ => (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)) w) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
    _ = Real.exp (1 / (8 * a)) * C
          * ∫ w in {w : ℝ | r ≤ |w|}, (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
        rw [MeasureTheory.integral_indicator hmeasSet]

/-- Pointwise `(1+|w|+w²)`-envelope for `gTilde` (order-0, coefficient `1`). -/
private lemma gTilde_le_poly (a μ x : ℝ) (hx : 1 < x) (w : ℝ) :
    |gTilde a μ x hx w| ≤ Real.exp (-a * w ^ 2) * (1 * (1 + |w| + w ^ 2)) := by
  have h := gTilde_le a μ x hx w
  have h1 : (1 : ℝ) ≤ 1 + |w| + w ^ 2 := by nlinarith [abs_nonneg w, sq_nonneg w]
  calc |gTilde a μ x hx w| ≤ Real.exp (-a * w ^ 2) := h
    _ = Real.exp (-a * w ^ 2) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-a * w ^ 2) * (1 * (1 + |w| + w ^ 2)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Pointwise `(1+|w|+w²)`-envelope for `gTilde2`, factored into a SINGLE
`a, μ, M1, M2`-polynomial coefficient. -/
private lemma gTilde2_le_poly (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a)
    (M1 : ℝ) (hM1 : 0 ≤ M1) (hM1b : ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1)
    (M2 : ℝ) (hM2 : 0 ≤ M2) (hM2b : ∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M2)
    (w : ℝ) :
    |gTilde2 a μ x hx w|
      ≤ Real.exp (-a * w ^ 2) *
          (((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2)
            * (1 + |w| + w ^ 2)) := by
  have h := gTilde2_le a μ x hx ha M1 hM1b M2 hM2b w
  have hc0 : (0 : ℝ) ≤ 2 * a + μ ^ 2 + 2 * M1 * |μ| + M2 := by positivity
  have hc1 : (0 : ℝ) ≤ 4 * a * |μ| + 4 * a * M1 := by positivity
  have hc2 : (0 : ℝ) ≤ 4 * a ^ 2 := by positivity
  have hpoly : (2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) * |w|
        + 4 * a ^ 2 * w ^ 2
      ≤ ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2)
          * (1 + |w| + w ^ 2) := by
    nlinarith [mul_nonneg hc0 (abs_nonneg w), mul_nonneg hc0 (sq_nonneg w),
      mul_nonneg hc1 (sq_nonneg w), mul_nonneg hc2 (abs_nonneg w)]
  calc |gTilde2 a μ x hx w|
      ≤ Real.exp (-a * w ^ 2) *
          (((4 * a ^ 2 * w ^ 2 + 2 * a + μ ^ 2) + 4 * a * |μ| * |w|)
            + 2 * M1 * (2 * a * |w| + |μ|) + M2) := h
    _ = Real.exp (-a * w ^ 2) *
          ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) * |w|
            + 4 * a ^ 2 * w ^ 2) := by ring
    _ ≤ Real.exp (-a * w ^ 2) *
          (((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2)
            * (1 + |w| + w ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le

/-- `gTilde(w)·e^{cw}` restricted to the `rIn`-tail: integrable, with a
support-restricted `c`-independent integral bound. -/
private lemma gTilde_cexp_bound_supp (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (c : ℂ)
    (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (gTilde a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a)) * 1
            * ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
                (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
  refine cexp_norm_integral_le_of_poly_bound_supp (gTilde a μ x hx) a ha
    (Payment.mirrorBump x hx).rIn 1 (by norm_num) (gTilde_continuous a μ x hx)
    (fun w hw => gTilde_eq_zero_of_mem_ball a μ x hx w (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hw))
    (fun w => gTilde_le_poly a μ x hx w) c hσ

/-- `gTilde2(w)·e^{cw}` restricted to the `rIn`-tail: integrable, with a
support-restricted `c`-independent integral bound, the explicit
`(a, μ, M1, M2)`-polynomial prefactor visible. -/
private lemma gTilde2_cexp_bound_supp (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a)
    (M1 : ℝ) (hM1 : 0 ≤ M1) (hM1b : ∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1)
    (M2 : ℝ) (hM2 : 0 ≤ M2) (hM2b : ∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M2)
    (c : ℂ) (hσ : |c.re| ≤ 1 / 2) :
    Integrable (fun w : ℝ => (gTilde2 a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ)))
      ∧ ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp (c * (w : ℂ))‖
          ≤ Real.exp (1 / (8 * a))
              * ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2)
            * ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
                (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
  refine cexp_norm_integral_le_of_poly_bound_supp (gTilde2 a μ x hx) a ha
    (Payment.mirrorBump x hx).rIn
    ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2)
    (by positivity) (gTilde2_continuous a μ x hx)
    (fun w hw => gTilde2_eq_zero_of_mem_ball a μ x hx w (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hw))
    (fun w => gTilde2_le_poly a μ x hx ha M1 hM1 hM1b M2 hM2 hM2b w) c hσ

set_option maxHeartbeats 1000000 in
/-- **Stage T2R (the rate, ledger 2026-07-11)**: companion to
`cutoff_error_height_decay` exposing the constant's explicit `a`-dependence
AND the support-restricted tail integral. `gTilde` and `gTilde2` vanish
identically on `Payment.mirrorBump`'s inner plateau `|w| < rIn`, so the
double-IBP bound only ever integrates the Gaussian TAIL at
`|w| ≥ rIn = (Payment.mirrorBump x hx).rIn`. The `a`-rate is now
closed-form: `2·exp(1/(8a))·(1 + C₂(a,μ,M1,M2))` — `exp(1/(8a))` the
drift-completion envelope (unchanged from `gauss_drift_le`), `C₂` an
EXPLICIT polynomial in `(a, μ, M1, M2)` — times the `rIn`-restricted tail
integral `∫_{|w|≥rIn} (1+|w|+w²)·exp(-(a/2)w²)`. `M1, M2` are the
(abstractly-bounded) sup-norms of `mirrorBump`'s first two derivatives:
`x`-dependent, `a`-INDEPENDENT — `Payment.mirrorBump x hx`'s underlying
`ContDiffBump` profile is a FIXED shape (Mathlib's `someContDiffBumpBase`
composed with an `x`-dependent affine rescaling by `rIn, rOut`, both
functions of `log x` alone, never of `a`), so for FIXED `x` the derivative
sup-bounds `M1, M2` produced by `mirrorBump_deriv_bounded` /
`mirrorBump_deriv2_bounded` do not see `a` at all — the `C₂` polynomial's
`a`-dependence is exhaustive. Their `x`-UNIFORMITY (whether one `M1, M2`
pair bounds the derivative for every level `x` at once, needed if T7 wants
to send `x → ∞` and `a → 0` together) is NOT settled here — the rescaling
`w ↦ rIn⁻¹·w` inside `ContDiffBump.toFun` scales the derivative norm by
`rIn⁻¹ ~ 2/log x`, so `M1, M2` generically GROW as `x → 1⁺` (rIn → 0) and
SHRINK as `x → ∞`; a uniform-in-`x` bound is a separate, open question left
to T7's assembly. -/
theorem cutoff_error_height_decay_rate (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) :
    ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1) ∧
      (∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M2) ∧
      ∀ ρ : ℂ, ρ.re ∈ Set.Icc (0 : ℝ) 1 →
        ‖mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖
          ≤ 2 * Real.exp (1 / (8 * a))
              * (1 + ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1)
                  + 4 * a ^ 2))
              * (∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
                  (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2))
            / (1 + ρ.im ^ 2) := by
  obtain ⟨M1, hM1, hM1b⟩ := mirrorBump_deriv_bounded x hx
  obtain ⟨M2, hM2, hM2b⟩ := mirrorBump_deriv2_bounded x hx
  refine ⟨M1, M2, hM1, hM2, hM1b, hM2b, fun ρ hρ => ?_⟩
  have hItailnonneg : (0 : ℝ) ≤ ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
      (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
    apply setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
    intro w _; positivity
  set E0 : ℝ := Real.exp (1 / (8 * a)) * 1
      * ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
          (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)
    with hE0def
  set E2 : ℝ := Real.exp (1 / (8 * a))
      * ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2)
      * ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
          (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2)
    with hE2def
  have hE0nonneg : (0 : ℝ) ≤ E0 := by
    rw [hE0def]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num)) hItailnonneg
  have hE2nonneg : (0 : ℝ) ≤ E2 := by
    rw [hE2def]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hItailnonneg
  have hYeq : 2 * Real.exp (1 / (8 * a))
      * (1 + ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2))
      * (∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
          (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2))
      = 2 * E0 + 2 * E2 := by rw [hE0def, hE2def]; ring
  rw [hYeq]
  have hbase := detunedWindow_cosGaussWin_diff_eq a μ x hx ha ρ
  rw [hbase]
  have hσ : |(ρ - 1 / 2 : ℂ).re| ≤ 1 / 2 := by
    have h12 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hcre : (ρ - 1 / 2 : ℂ).re = ρ.re - 1 / 2 := by
      rw [Complex.sub_re, h12, Complex.ofReal_re]
    rw [hcre, abs_le]
    obtain ⟨h1, h2⟩ := hρ
    constructor <;> linarith
  have hcim : (ρ - 1 / 2 : ℂ).im = ρ.im := by
    have h12 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [Complex.sub_im, h12, Complex.ofReal_im, sub_zero]
  by_cases hγ : |ρ.im| ≤ 1
  · have hflat := (gTilde_cexp_bound_supp a μ x hx ha (ρ - 1 / 2) hσ).2
    have h2 : 1 + ρ.im ^ 2 ≤ 2 := by
      have hb := sq_le_sq' (abs_le.mp hγ).1 (abs_le.mp hγ).2
      rw [one_pow] at hb
      linarith [hb]
    have hXnonneg : (0 : ℝ) ≤
        ‖∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := norm_nonneg _
    rw [le_div_iff₀ (by nlinarith [sq_nonneg ρ.im] : (0 : ℝ) < 1 + ρ.im ^ 2)]
    have hkey := mul_le_mul hflat h2 (by linarith [sq_nonneg ρ.im] : (0 : ℝ) ≤ 1 + ρ.im ^ 2)
      hE0nonneg
    rw [← hE0def] at hkey
    linarith [hkey, hE2nonneg]
  · push_neg at hγ
    have hγ2 : 1 < ρ.im ^ 2 := by
      by_cases h : 0 ≤ ρ.im
      · rw [abs_of_nonneg h] at hγ; nlinarith [hγ]
      · push_neg at h
        rw [abs_of_neg h] at hγ; nlinarith [hγ]
    have hcbound : |ρ.im| ≤ ‖(ρ - 1 / 2 : ℂ)‖ := hcim ▸ Complex.abs_im_le_norm (ρ - 1 / 2 : ℂ)
    have hcpos : (1 : ℝ) < ‖(ρ - 1 / 2 : ℂ)‖ := lt_of_lt_of_le hγ hcbound
    have hcne : (ρ - 1 / 2 : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hcpos
      linarith
    have hFhd : ∀ w : ℝ,
        HasDerivAt (fun w : ℝ => ((gTilde a μ x hx w : ℝ) : ℂ)) ((gTilde1 a μ x hx w : ℝ) : ℂ) w :=
      fun w => (gTilde_hasDerivAt a μ x hx w).ofReal_comp
    have hF1hd : ∀ w : ℝ,
        HasDerivAt (fun w : ℝ => ((gTilde1 a μ x hx w : ℝ) : ℂ)) ((gTilde2 a μ x hx w : ℝ) : ℂ) w :=
      fun w => (gTilde1_hasDerivAt a μ x hx w).ofReal_comp
    have hG0 := gTilde_cexp_bound_supp a μ x hx ha (ρ - 1 / 2) hσ
    have hG1 := gTilde1_cexp_bound a μ x hx ha M1 hM1 hM1b (ρ - 1 / 2) hσ
    have hG2 := gTilde2_cexp_bound_supp a μ x hx ha M1 hM1 hM1b M2 hM2 hM2b (ρ - 1 / 2) hσ
    have hG0v : Integrable (fun w : ℝ =>
        (gTilde a μ x hx w : ℂ) * (Complex.exp ((ρ - 1 / 2) * (w : ℂ)) / (ρ - 1 / 2))) := by
      have hbase' := hG0.1.const_mul (1 / (ρ - 1 / 2))
      refine hbase'.congr (ae_of_all _ fun w => ?_)
      ring
    have hG1v : Integrable (fun w : ℝ =>
        (gTilde1 a μ x hx w : ℂ) * (Complex.exp ((ρ - 1 / 2) * (w : ℂ)) / (ρ - 1 / 2))) := by
      have hbase' := hG1.1.const_mul (1 / (ρ - 1 / 2))
      refine hbase'.congr (ae_of_all _ fun w => ?_)
      ring
    have hG2v : Integrable (fun w : ℝ =>
        (gTilde2 a μ x hx w : ℂ) * (Complex.exp ((ρ - 1 / 2) * (w : ℂ)) / (ρ - 1 / 2))) := by
      have hbase' := hG2.1.const_mul (1 / (ρ - 1 / 2))
      refine hbase'.congr (ae_of_all _ fun w => ?_)
      ring
    have hibp1 : (∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = -(1 / (ρ - 1 / 2))
          * ∫ w : ℝ, (gTilde1 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ibp_step_integrable (fun w => ((gTilde a μ x hx w : ℝ) : ℂ))
        (fun w => ((gTilde1 a μ x hx w : ℝ) : ℂ)) (ρ - 1 / 2) hcne hFhd hG0.1 hG1v hG0v
    have hibp2 : (∫ w : ℝ, (gTilde1 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = -(1 / (ρ - 1 / 2))
          * ∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) :=
      ibp_step_integrable (fun w => ((gTilde1 a μ x hx w : ℝ) : ℂ))
        (fun w => ((gTilde2 a μ x hx w : ℝ) : ℂ)) (ρ - 1 / 2) hcne hF1hd hG1.1 hG2v hG1v
    have halg : ∀ Y : ℂ,
        -(1 / (ρ - 1 / 2)) * (-(1 / (ρ - 1 / 2)) * Y) = (1 / (ρ - 1 / 2) ^ 2) * Y := by
      intro Y
      field_simp
    have hcombine : (∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = (1 / (ρ - 1 / 2) ^ 2)
          * ∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
      rw [hibp1, hibp2, halg]
    have hnc2 : ‖(1 / (ρ - 1 / 2) ^ 2 : ℂ)‖ = 1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 := by
      rw [norm_div, norm_one, norm_pow]
    have hnormbound : ‖∫ w : ℝ, (gTilde a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
        = (1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2)
          * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := by
      rw [hcombine, norm_mul, hnc2]
    have hcsq : ρ.im ^ 2 ≤ ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 := by
      have h0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
      nlinarith [hcbound, h0, norm_nonneg (ρ - 1 / 2 : ℂ), sq_abs ρ.im]
    have hcnorm_pos : (0 : ℝ) < ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 := by nlinarith [hcpos]
    have hinv_le : (1 : ℝ) / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2 ≤ 1 / ρ.im ^ 2 :=
      one_div_le_one_div_of_le (by linarith [hγ2]) hcsq
    rw [hnormbound]
    have hstep1 : (1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2)
        * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
        ≤ (1 / ρ.im ^ 2) * E2 := by
      have hgnn : (0 : ℝ) ≤ 1 / ρ.im ^ 2 := by positivity
      calc (1 / ‖(ρ - 1 / 2 : ℂ)‖ ^ 2)
              * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
          ≤ (1 / ρ.im ^ 2)
              * ‖∫ w : ℝ, (gTilde2 a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := by
            apply mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
        _ ≤ (1 / ρ.im ^ 2) * E2 := by
            apply mul_le_mul_of_nonneg_left _ hgnn
            rw [hE2def]; exact hG2.2
    have hstep2 : (1 / ρ.im ^ 2) * E2 ≤ 2 * E2 / (1 + ρ.im ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_bound_helper E2 (ρ.im ^ 2) hE2nonneg hγ2
    have hstep3 : 2 * E2 / (1 + ρ.im ^ 2) ≤ (2 * E0 + 2 * E2) / (1 + ρ.im ^ 2) := by
      gcongr
      linarith [hE0nonneg]
    linarith [hstep1, hstep2, hstep3]

end RiemannHypothesis.KnifeT2
