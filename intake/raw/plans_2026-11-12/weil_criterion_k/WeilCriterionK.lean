-- rh-lean's own. Builds on the thesis modules `RiemannHypothesis.*`, `RHWindow.PhotonFree` (the unit-11 Gate-A layout of
-- intake/raw/thesis_rh/lean_rh_final and intake/raw/plans_2026-10-30/window_doors, committed as intake/raw/plans_2026-11-12/thesis_unit11_layout/ and compiled
-- at the pin by its build.sh into .lake/intake_thesis, where their declarations are public), on `ChiZeroFamily` (this folder, built by `build.sh`) and on
-- the intake `RH.Plans.DedekindGaussian`. `annihilatorPolyBound_sq_le_of_strip` and `far_key_bound_of_strip` are the
-- thesis's `AnnihilatorTail.annihilatorPolyBound_sq_le` and `ZoneTwoTaper.far_key_bound` with the zero of `ξ` replaced by a
-- point of the open strip (the proofs read only `0 < Re ρ < 1`); the window argument is the thesis's
-- `ZoneTwoTaper.exists_window_weilForm_neg_taper` and `PhotonFree.exists_photonFree_window_neg` run on the zeros of `ξ`
-- and the zeros of a `ChiZeroFamily` together. Does not import `QiChain` (its imports carry the vendored
-- `RiemannHypothesis.WeilForm` of Vendor/Nov08, which clashes with the thesis module of the same name).
import RHWindow.PhotonFree
import ChiZeroFamily

/-!
# `WeilCriterionK` from the explicit formula of `L(·, χ₋₄)`

`RH.QiChain.WeilCriterionK` asks: an off-line zero `ρ₀` of `ξ` gives a pole-free window `G` with
`weilFormK x G = weilForm x G + weilFormChi x G < 0`. With a zero family for `weilFormChi` (`ChiZeroFamily`), both parts are
zero sums of the same transform `Re Z_G(ρ)`, and the thesis's window argument for `ζ` runs on the union of the two zero
sets: the taper window resonant at `ρ₀`, dressed by an annihilator whose roots are the shift-squares `(ρ − ½)²` of every
zero of `ξ` and of `L(·, χ₋₄)` in the height band `|Im ρ ∓ Im ρ₀| ≤ 1` outside the four-point orbit of `ρ₀`, the pole point
`¼`, and a real phantom root. Then

* the term at `ρ₀` is `≤ −A₀` (`A₀ > 0` the squared dressing at `ρ₀`);
* the other orbit points, of either function, carry the same `Re Z_G(ρ₀) < 0`: their terms are `≤ 0`;
* the annihilated band zeros carry `0`;
* every far zero, of either function, is bounded by `farConst a · m_ρ/‖ρ‖²` (the thesis bound reads only `0 < Re ρ < 1`),
  and `farConst a → 0` as the width `a → 0`.

So `weilFormK x G ≤ −A₀ + farConst a · (Σ_ξ + Σ_L) m_ρ/‖ρ‖² < 0` at a small width. Nothing is assumed about where the zeros
of `L(·, χ₋₄)` lie inside the strip.

* `exists_photonFree_windowK_neg`: the window, for any `ChiZeroFamily`.
* `weilCriterionK_of_chiZeroFamily`, `weilCriterionK_of_explicitFormulaChi`: the statement of `WeilCriterionK` (its body,
  verbatim), from a zero family and from `ExplicitFormulaChi`.
* `riemannHypothesis_of_pfLevelK_of_explicitFormulaChi`: `ExplicitFormulaChi` and `PFLevelK` at every level give Mathlib's
  RH (the `ℚ(i)` door with `WeilCriterionK` discharged).
-/

set_option autoImplicit false
noncomputable section

namespace RH.WCK

open Complex Real MeasureTheory
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi
open RiemannHypothesis.Annihilator RiemannHypothesis.AnnihilatorTail RiemannHypothesis.ZoneTwoTaper
open RH.Plans.DedekindGaussian (weilFormChi weilFormK PFLevelK)

/-! ## The two namings of the thesis objects -/

/-- `zeroTransformK` is the thesis's `zeroTransform`. -/
theorem zeroTransformK_eq (g : ℝ → ℝ) (ρ : ℂ) : zeroTransformK g ρ = zeroTransform g ρ := rfl

/-- A window of the sealed definitions is a window of the thesis modules. -/
theorem isWindow_of_thesis {x : ℝ} {g : ℝ → ℝ} (h : RH.Thesis.IsWindow x g) : IsWindow x g :=
  ⟨h.smooth, h.even, h.support⟩

/-- A window of the thesis modules is a window of the sealed definitions. -/
theorem thesis_of_isWindow {x : ℝ} {g : ℝ → ℝ} (h : IsWindow x g) : RH.Thesis.IsWindow x g :=
  ⟨h.smooth, h.even, h.support⟩

/-- `weilFormK x g = weilForm x g + weilFormChi x g` with the thesis module's `weilForm`. -/
theorem weilFormK_eq (x : ℝ) (g : ℝ → ℝ) : weilFormK x g = weilForm x g + weilFormChi x g := rfl

/-! ## Points of the open strip -/

/-- `(Re ρ − ½)² < ¼` on the open strip. -/
theorem shift_sq_lt_quarter_of_strip {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : (ρ.re - 1 / 2) ^ 2 < 1 / 4 := by
  nlinarith

/-- `|Re ρ − ½| ≤ ½` on the open strip. -/
theorem abs_shift_le_of_strip {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : |ρ.re - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- `‖ρ‖² ≤ 1 + (Im ρ)²` on the open strip. -/
theorem norm_sq_le_of_strip {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ‖ρ‖ ^ 2 ≤ 1 + ρ.im ^ 2 := by
  have heq := Complex.sq_norm_sub_sq_im ρ
  nlinarith

/-- `0 < ‖ρ‖²` when `Re ρ > 0`. -/
theorem norm_sq_pos_of_strip {ρ : ℂ} (h0 : 0 < ρ.re) : 0 < ‖ρ‖ ^ 2 := by
  have heq := Complex.sq_norm_sub_sq_im ρ
  nlinarith [sq_nonneg ρ.im]

/-- `(‖ρ‖ + 1)² ≤ 4(1 + (Im ρ)²)` on the open strip. -/
theorem norm_add_one_sq_le_of_strip {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (‖ρ‖ + 1) ^ 2 ≤ 4 * (1 + ρ.im ^ 2) := by
  have hns := norm_sq_le_of_strip h0 h1
  nlinarith [sq_nonneg (‖ρ‖ - 1), norm_nonneg ρ, sq_nonneg ρ.im]

/-- The annihilator polynomial's squared growth at a point of the open strip:
`(annihilatorPolyBound rs ρ)² ≤ C_rs² · 4^{4n} · (1 + (Im ρ)²)^{4n}`. Proof path: the far bound for the zeros of `L(·, χ₋₄)`. -/
theorem annihilatorPolyBound_sq_le_of_strip (rs : List ℂ) {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    (annihilatorPolyBound rs ρ) ^ 2
      ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
          * (1 + ρ.im ^ 2) ^ (4 * rs.length) := by
  set n : ℕ := rs.length with hndef
  have hCrsnn := annihilatorPolyBoundConst_nonneg rs
  have hpoly1 : annihilatorPolyBound rs ρ
      ≤ annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ.im ^ 2) ^ (2 * n) := by
    unfold annihilatorPolyBound
    rw [← hndef]
    have hsq := norm_add_one_sq_le_of_strip hre0 hre1
    have hstep : (‖ρ‖ + 1) ^ (4 * n) ≤ (4 * (1 + ρ.im ^ 2)) ^ (2 * n) := by
      have h4n : 4 * n = 2 * (2 * n) := by ring
      rw [h4n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq (2 * n)
    calc annihilatorPolyBoundConst rs * (‖ρ‖ + 1) ^ (4 * n)
        ≤ annihilatorPolyBoundConst rs * (4 * (1 + ρ.im ^ 2)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hstep hCrsnn
      _ = annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ.im ^ 2) ^ (2 * n) := by
          rw [mul_pow]; ring
  have hbnn : 0 ≤ annihilatorPolyBound rs ρ := annihilatorPolyBound_nonneg rs ρ
  have hsq := pow_le_pow_left₀ hbnn hpoly1 2
  calc (annihilatorPolyBound rs ρ) ^ 2
      ≤ (annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ.im ^ 2) ^ (2 * n)) ^ 2 := hsq
    _ = (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * n) * (1 + ρ.im ^ 2) ^ (4 * n) := by
        have e1 : ((4 : ℝ) ^ (2 * n)) ^ 2 = (4 : ℝ) ^ (4 * n) := by
          rw [← pow_mul]; congr 1; ring
        have e2 : ((1 + ρ.im ^ 2) ^ (2 * n)) ^ 2 = (1 + ρ.im ^ 2) ^ (4 * n) := by
          rw [← pow_mul]; congr 1; ring
        calc (annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ.im ^ 2) ^ (2 * n)) ^ 2
            = (annihilatorPolyBoundConst rs) ^ 2 * ((4 : ℝ) ^ (2 * n)) ^ 2
                * ((1 + ρ.im ^ 2) ^ (2 * n)) ^ 2 := by ring
          _ = (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * n)
                * (1 + ρ.im ^ 2) ^ (4 * n) := by rw [e1, e2]

/-- **The far bound at a point of the open strip.** For a point `ρ` with `0 < Re ρ < 1` at distance `≥ 7/8` from `±μ` in
height, `(1 + (Im ρ)²) · |Re Z_G(ρ)| ≤ farConst a M Mt rs` for the dressed taper window `G`. Proof path: the far zeros of
`L(·, χ₋₄)` in the window argument for `WeilCriterionK`. -/
theorem far_key_bound_of_strip
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (μ M : ℝ) (hM : 0 ≤ M) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (rs : List ℂ) (ρ : ℂ) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (hfar1 : 7 / 8 ≤ |ρ.im + μ|) (hfar2 : 7 / 8 ≤ |ρ.im - μ|) :
    (1 + ρ.im ^ 2)
        * |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ).re|
      ≤ farConst a M Mt rs := by
  set n : ℕ := rs.length with hndef
  set m : ℕ := 4 * n + 1 with hmdef
  set g : ℝ → ℝ := taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)
    with hgdef
  have hwin : IsWindow (windowLevelAt (1 / a)) g := isWindow_taperWindow _ _ _ _
  set u : ℝ := 1 + ρ.im ^ 2 with hudef
  have hu1 : (1:ℝ) ≤ u := by rw [hudef]; nlinarith [sq_nonneg ρ.im]
  have hu0 : (0:ℝ) < u := by linarith
  set S : ℝ := farSup a (7 / 8) with hSdef
  have hS0 : 0 ≤ S := farSup_nonneg a (7 / 8)
  set Crs : ℝ := annihilatorPolyBoundConst rs with hCrsdef
  have hCrs0 : 0 ≤ Crs := annihilatorPolyBoundConst_nonneg rs
  -- the structural bridge
  have hstruct := zeroTransform_annihilator_dressed_bound hwin rs ρ
  have hpoly := annihilatorPolyBound_sq_le_of_strip rs hre0 hre1
  rw [← hCrsdef, ← hndef, ← hudef] at hpoly
  -- the far-zero envelope
  have hstripsq := shift_sq_lt_quarter_of_strip hre0 hre1
  have hsup : ‖mellinWindow g ρ‖ ≤ S :=
    norm_mellinWindow_taperWindow_le_farSup a ha μ (7 / 8) (by norm_num) ρ hstripsq
      hfar1 hfar2
  have hdecay0 := norm_mellinWindow_taperWindow_pow_le_majorant m M hM a μ ha ha1 hμ Mt hMt0 hMt
    ρ (abs_shift_le_of_strip hre0 hre1)
  rw [← hgdef] at hdecay0
  clear_value n m g u S Crs
  have hMnn : (0:ℝ) ≤ ‖mellinWindow g ρ‖ := norm_nonneg _
  have hpow0 : (0:ℝ) ≤ u ^ (4 * n) := by positivity
  by_cases hlow : ρ.im ^ 2 ≤ 1
  · -- LOW regime: the polynomial is bounded outright
    have hu2 : u ≤ 2 := by rw [hudef]; linarith
    have hupow : u ^ (4 * n) ≤ (2:ℝ) ^ (4 * n) := pow_le_pow_left₀ (by linarith) hu2 _
    have hsq : ‖mellinWindow g ρ‖ ^ 2 ≤ S ^ 2 := by
      nlinarith [hsup, hMnn, hS0]
    have hchain : |(zeroTransform (annihilatorOp rs g) ρ).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2 := by
      refine le_trans hstruct ?_
      have hA : (annihilatorPolyBound rs ρ) ^ 2
          ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) := by
        refine le_trans hpoly ?_
        have hbb : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) := by positivity
        exact mul_le_mul_of_nonneg_left hupow hbb
      have hB : (0:ℝ) ≤ (annihilatorPolyBound rs ρ) ^ 2 := sq_nonneg _
      have hC : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) := by positivity
      have hsq0 : (0:ℝ) ≤ ‖mellinWindow g ρ‖ ^ 2 := sq_nonneg _
      exact mul_le_mul hA hsq hsq0 hC
    have hfinal : u * |(zeroTransform (annihilatorOp rs g) ρ).re|
        ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2 := by
      have habs0 : (0:ℝ) ≤ |(zeroTransform (annihilatorOp rs g) ρ).re| := abs_nonneg _
      have h8 : (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) = (8:ℝ) ^ (4 * n) := by
        rw [← mul_pow]; norm_num
      have hstep : u * |(zeroTransform (annihilatorOp rs g) ρ).re|
          ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) := by
        have h1 : u * |(zeroTransform (annihilatorOp rs g) ρ).re|
            ≤ 2 * |(zeroTransform (annihilatorOp rs g) ρ).re| :=
          mul_le_mul_of_nonneg_right hu2 habs0
        have h2 : (2:ℝ) * |(zeroTransform (annihilatorOp rs g) ρ).re|
            ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) :=
          mul_le_mul_of_nonneg_left hchain (by norm_num)
        linarith
      calc u * |(zeroTransform (annihilatorOp rs g) ρ).re|
          ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) := hstep
        _ = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2 := by rw [← h8]; ring
    have hrest : (0:ℝ) ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S
        * (decayCoeff (2 * (4 * n + 1)) M (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * n + 1) + 1) * Real.exp (1 / (16 * a))) := by
      have hD := decayCoeff_nonneg (2 * (4 * n + 1)) M
        (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j) hM (Finset.sum_nonneg fun j _ => hMt0 j)
      have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * (4 * n + 1) + 1) := by positivity
      have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
      have hfirst : (0:ℝ) ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S := by
        positivity
      exact mul_nonneg hfirst (mul_nonneg (mul_nonneg hD hpow) hexp.le)
    have hfc : farConst a M Mt rs
        = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2
          + Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S
            * (decayCoeff (2 * (4 * n + 1)) M (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j)
              * (1 / a) ^ (2 * (4 * n + 1) + 1) * Real.exp (1 / (16 * a))) := by
      rw [hCrsdef, hSdef, hndef]
      rfl
    rw [hfc]
    linarith [hfinal, hrest]
  · -- HIGH regime: the `2m`-fold decay
    have him1 : 1 < ρ.im ^ 2 := by push_neg at hlow; linarith
    have hshift : u / 2 ≤ ‖ρ - 1 / 2‖ ^ 2 := by
      rw [norm_shift_sq, hudef]
      nlinarith [sq_nonneg (ρ.re - 1 / 2), him1]
    have hdecay := hdecay0
    set Dec : ℝ := decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j)
      * (1 / a) ^ (2 * m + 1) * Real.exp (1 / (16 * a)) with hDecdef
    have hDec0 : 0 ≤ Dec := by
      have hD := decayCoeff_nonneg (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) hM
        (Finset.sum_nonneg fun j _ => hMt0 j)
      have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * m + 1) := by positivity
      have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
      rw [hDecdef]
      exact mul_nonneg (mul_nonneg hD hpow) hexp.le
    clear_value Dec
    -- transfer the decay to a bound on ‖M‖ itself
    have hpowu : (u / 2) ^ m ≤ ‖ρ - 1 / 2‖ ^ (2 * m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hshift m
    have hMle : (u / 2) ^ m * ‖mellinWindow g ρ‖ ≤ Dec := by
      refine le_trans ?_ hdecay
      exact mul_le_mul_of_nonneg_right hpowu hMnn
    -- assemble
    have hupos : (0:ℝ) < (u / 2) ^ m := by positivity
    have hkey : u ^ (4 * n) * ‖mellinWindow g ρ‖ ^ 2
        ≤ (2:ℝ) ^ m * Dec * S / u := by
      have h1 : ‖mellinWindow g ρ‖ ^ 2
          ≤ ‖mellinWindow g ρ‖ * S := by nlinarith [hsup, hMnn]
      have h2 : u ^ (4 * n) * (‖mellinWindow g ρ‖ * S)
          ≤ u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) := by
        have hMdiv : ‖mellinWindow g ρ‖ ≤ Dec / (u / 2) ^ m := by
          rw [le_div_iff₀ hupos]
          calc ‖mellinWindow g ρ‖ * (u / 2) ^ m
              = (u / 2) ^ m * ‖mellinWindow g ρ‖ := by ring
            _ ≤ Dec := hMle
        have := mul_le_mul_of_nonneg_right hMdiv hS0
        exact mul_le_mul_of_nonneg_left this hpow0
      have h3 : u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) = (2:ℝ) ^ m * Dec * S / u := by
        have hune : u ≠ 0 := ne_of_gt hu0
        have hupow_ne : u ^ (4 * n) ≠ 0 := pow_ne_zero _ hune
        rw [hmdef, div_pow, pow_succ, pow_succ]
        field_simp
      calc u ^ (4 * n) * ‖mellinWindow g ρ‖ ^ 2
          ≤ u ^ (4 * n) * (‖mellinWindow g ρ‖ * S) := mul_le_mul_of_nonneg_left h1 hpow0
        _ ≤ u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) := h2
        _ = (2:ℝ) ^ m * Dec * S / u := h3
    have hchain : |(zeroTransform (annihilatorOp rs g) ρ).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u) := by
      refine le_trans hstruct ?_
      have hstep : (annihilatorPolyBound rs ρ) ^ 2 * ‖mellinWindow g ρ‖ ^ 2
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n) * u ^ (4 * n)) * ‖mellinWindow g ρ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      have hcoef : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) := by positivity
      have hstep2 : (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * (u ^ (4 * n) * ‖mellinWindow g ρ‖ ^ 2)
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * ((2:ℝ) ^ m * Dec * S / u) :=
        mul_le_mul_of_nonneg_left hkey hcoef
      calc (annihilatorPolyBound rs ρ) ^ 2 * ‖mellinWindow g ρ‖ ^ 2
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n) * u ^ (4 * n)) * ‖mellinWindow g ρ‖ ^ 2 := hstep
        _ = (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * (u ^ (4 * n) * ‖mellinWindow g ρ‖ ^ 2) := by ring
        _ ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * ((2:ℝ) ^ m * Dec * S / u) := hstep2
        _ = Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u) := by ring
    have hfinal : u * |(zeroTransform (annihilatorOp rs g) ρ).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
      have h1 : u * |(zeroTransform (annihilatorOp rs g) ρ).re|
          ≤ u * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u)) :=
        mul_le_mul_of_nonneg_left hchain hu0.le
      have h2 : u * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u))
          = Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
        field_simp
      linarith [h1, h2]
    have hfirst : (0:ℝ) ≤ 2 * Crs ^ 2 * (8 : ℝ) ^ (4 * n) * S ^ 2 := by positivity
    have hfc : farConst a M Mt rs
        = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2
          + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
      rw [hCrsdef, hSdef, hDecdef, hmdef, hndef]
      unfold farConst
      ring
    rw [hfc]
    linarith [hfinal, hfirst]


/-- **The far term at a point of the open strip**, in the weighted shape: with multiplicity `m`,
`|m · Re Z_G(ρ)| ≤ farConst a M Mt rs · m/‖ρ‖²`. Proof path: the far zeros of `L(·, χ₋₄)` in the window argument for
`WeilCriterionK`. -/
theorem far_term_le_of_strip
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (μ M : ℝ) (hM : 0 ≤ M) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (rs : List ℂ) (ρ : ℂ) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (m : ℕ)
    (hfar1 : 7 / 8 ≤ |ρ.im + μ|) (hfar2 : 7 / 8 ≤ |ρ.im - μ|) :
    |(m : ℝ) * (zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha))) ρ).re|
      ≤ farConst a M Mt rs * ((m : ℝ) / ‖ρ‖ ^ 2) := by
  have hkey := far_key_bound_of_strip a ha ha1 μ M hM hμ Mt hMt0 hMt rs ρ hre0 hre1 hfar1 hfar2
  have hfc0 : 0 ≤ farConst a M Mt rs := farConst_nonneg a M hM Mt hMt0 rs ha
  have hm0 : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hu0 : (0:ℝ) < 1 + ρ.im ^ 2 := by positivity
  have hn0 : (0:ℝ) < ‖ρ‖ ^ 2 := norm_sq_pos_of_strip hre0
  have hle : ‖ρ‖ ^ 2 ≤ 1 + ρ.im ^ 2 := norm_sq_le_of_strip hre0 hre1
  have h1 : |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha))) ρ).re|
      ≤ farConst a M Mt rs / (1 + ρ.im ^ 2) := by
    rw [le_div_iff₀ hu0]
    linarith [hkey]
  have h2 : farConst a M Mt rs / (1 + ρ.im ^ 2) ≤ farConst a M Mt rs / ‖ρ‖ ^ 2 :=
    div_le_div_of_nonneg_left hfc0 hn0 hle
  rw [abs_mul, abs_of_nonneg hm0]
  calc (m : ℝ) * |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
          (one_lt_windowLevelAt_inv a ha))) ρ).re|
      ≤ (m : ℝ) * (farConst a M Mt rs / ‖ρ‖ ^ 2) := mul_le_mul_of_nonneg_left (le_trans h1 h2) hm0
    _ = farConst a M Mt rs * ((m : ℝ) / ‖ρ‖ ^ 2) := by ring

/-! ## The four-point orbit as a set of complex numbers -/

/-- The four-point orbit `{ρ₀, 1 − ρ₀, ρ̄₀, 1 − ρ̄₀}`. -/
def orbit4 (ρ₀ : ℂ) : Set ℂ := {ρ₀, 1 - ρ₀, (starRingEnd ℂ) ρ₀, 1 - (starRingEnd ℂ) ρ₀}

/-- `Re Z_G` is constant on the four-point orbit, for every real `G`. Proof path: zeros of `L(·, χ₋₄)` on the orbit of
`ρ₀` carry the same negative term as `ρ₀`. -/
theorem zeroTransform_re_eq_of_mem_orbit4 (G : ℝ → ℝ) {ρ₀ ρ : ℂ} (h : ρ ∈ orbit4 ρ₀) :
    (zeroTransform G ρ).re = (zeroTransform G ρ₀).re := by
  simp only [orbit4, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h <;> subst h
  · rfl
  · exact zeroTransform_re_eq_of_reflect G ρ₀
  · exact zeroTransform_re_eq_of_conj G ρ₀
  · exact zeroTransform_orbit_partner_re_eq G ρ₀

/-- Off the orbit, `(ρ₀ − ½)² ≠ (ρ − ½)²`. Proof path: the annihilator does not vanish at `ρ₀`. -/
theorem shift_sq_sub_ne_zero {ρ₀ ρ : ℂ} (h : ρ ∉ orbit4 ρ₀) : (ρ₀ - 1 / 2) ^ 2 - (ρ - 1 / 2) ^ 2 ≠ 0 := by
  intro heq
  have heq' : (ρ₀ - 1 / 2) ^ 2 = (ρ - 1 / 2) ^ 2 := by linear_combination heq
  apply h
  simp only [orbit4, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq' with h1 | h1
  · left; linear_combination -h1
  · right; left; linear_combination h1

/-- Off the orbit, `(ρ₀ − ½)² ≠ conj((ρ − ½)²)`. Proof path: the annihilator does not vanish at `ρ₀`. -/
theorem shift_sq_sub_conj_ne_zero {ρ₀ ρ : ℂ} (h : ρ ∉ orbit4 ρ₀) :
    (ρ₀ - 1 / 2) ^ 2 - (starRingEnd ℂ) ((ρ - 1 / 2) ^ 2) ≠ 0 := by
  intro heq
  have hhalf : (starRingEnd ℂ) ((1 : ℂ) / 2) = 1 / 2 := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) from by norm_num, Complex.conj_ofReal]
  have hconjeq : (starRingEnd ℂ) ((ρ - 1 / 2) ^ 2) = ((starRingEnd ℂ) ρ - 1 / 2) ^ 2 := by
    rw [map_pow, map_sub, hhalf]
  rw [hconjeq] at heq
  have heq' : (ρ₀ - 1 / 2) ^ 2 = ((starRingEnd ℂ) ρ - 1 / 2) ^ 2 := by linear_combination heq
  apply h
  simp only [orbit4, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq' with h1 | h1
  · right; right; left
    have hstep : ρ₀ = (starRingEnd ℂ) ρ := by linear_combination h1
    rw [hstep, Complex.conj_conj]
  · right; right; right
    have hstep : ρ₀ = 1 - (starRingEnd ℂ) ρ := by linear_combination h1
    have hc : (starRingEnd ℂ) ρ₀ = 1 - ρ := by rw [hstep, map_sub, map_one, Complex.conj_conj]
    linear_combination hc

/-! ## The band zeros of a `ChiZeroFamily` and their root list -/

/-- The zeros of positive multiplicity in the height band `|Im ρ ∓ Im ρ₀| ≤ 1` form a finite set: their weights
`m/‖ρ‖²` are bounded below by `1/(1 + (|Im ρ₀| + 1)²)` and summable. -/
theorem finite_nearZ (F : ChiZeroFamily) (ρ₀ : ℂ) :
    {z : F.Z | F.mult z ≠ 0 ∧ (|(F.val z).im - ρ₀.im| ≤ 1 ∨ |(F.val z).im + ρ₀.im| ≤ 1)}.Finite := by
  set c : ℝ := 1 / (1 + (|ρ₀.im| + 1) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hev := F.summable_weight.tendsto_cofinite_zero.eventually (gt_mem_nhds hc0)
  have hfin := Filter.eventually_cofinite.mp hev
  refine hfin.subset ?_
  intro z hz
  obtain ⟨hm, hnear⟩ := hz
  show ¬((F.mult z : ℝ) / ‖F.val z‖ ^ 2 < c)
  rw [not_lt]
  have hm1 : (1 : ℝ) ≤ (F.mult z : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hγ0 := abs_nonneg ρ₀.im
  have hγ1 := le_abs_self ρ₀.im
  have hγ2 := neg_abs_le ρ₀.im
  have him : |(F.val z).im| ≤ |ρ₀.im| + 1 := by
    rw [abs_le]
    rcases hnear with h | h
    · rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
    · rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
  have hsq : (F.val z).im ^ 2 ≤ (|ρ₀.im| + 1) ^ 2 := by
    have h2 := sq_abs (F.val z).im
    nlinarith [abs_nonneg (F.val z).im]
  have hn := norm_sq_le_of_strip (F.re_pos z) (F.re_lt_one z)
  have hnpos := norm_sq_pos_of_strip (F.re_pos z)
  have h1 : c ≤ 1 / ‖F.val z‖ ^ 2 := by
    rw [hc]
    exact one_div_le_one_div_of_le hnpos (by linarith)
  have h2 : 1 / ‖F.val z‖ ^ 2 ≤ (F.mult z : ℝ) / ‖F.val z‖ ^ 2 :=
    div_le_div_of_nonneg_right hm1 hnpos.le
  linarith

/-- The band zeros of positive multiplicity outside the four-point orbit of `ρ₀`. -/
def nearSetChi (F : ChiZeroFamily) (ρ₀ : ℂ) : Set F.Z :=
  {z | F.mult z ≠ 0 ∧ (|(F.val z).im - ρ₀.im| ≤ 1 ∨ |(F.val z).im + ρ₀.im| ≤ 1) ∧ F.val z ∉ orbit4 ρ₀}

/-- `nearSetChi F ρ₀` is finite. -/
theorem nearSetChi_finite (F : ChiZeroFamily) (ρ₀ : ℂ) : (nearSetChi F ρ₀).Finite :=
  (finite_nearZ F ρ₀).subset fun _ hz => ⟨hz.1, hz.2.1⟩

/-- The shift-squares `(ρ − ½)²` of the band zeros of `L(·, χ₋₄)` outside the orbit of `ρ₀`: the roots that annihilate
them. -/
def rootListChi (F : ChiZeroFamily) (ρ₀ : ℂ) : List ℂ :=
  (nearSetChi_finite F ρ₀).toFinset.toList.map fun z => (F.val z - 1 / 2) ^ 2

/-- Every band zero outside the orbit has its shift-square in `rootListChi`. -/
theorem mem_rootListChi {F : ChiZeroFamily} {ρ₀ : ℂ} {z : F.Z} (hz : z ∈ nearSetChi F ρ₀) :
    (F.val z - 1 / 2) ^ 2 ∈ rootListChi F ρ₀ :=
  List.mem_map.mpr ⟨z, by rw [Finset.mem_toList, Set.Finite.mem_toFinset]; exact hz, rfl⟩

/-- The annihilator polynomial of `rootListChi F ρ₀` does not vanish at `ρ₀`. Proof path: the dressing keeps the main
term at `ρ₀`. -/
theorem annPoly_rootListChi_ne_zero (F : ChiZeroFamily) (ρ₀ : ℂ) :
    AnnihilatorAssembly.annPoly (rootListChi F ρ₀) ρ₀ ≠ 0 := by
  unfold AnnihilatorAssembly.annPoly
  refine List.prod_ne_zero ?_
  intro h0
  obtain ⟨r, hrmem, hreq⟩ := List.mem_map.mp h0
  unfold rootListChi at hrmem
  obtain ⟨z, hzmem, hzeq⟩ := List.mem_map.mp hrmem
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hzmem
  have horb := hzmem.2.2
  have hf1 : (ρ₀ - 1 / 2) ^ 2 - r ≠ 0 := by rw [← hzeq]; exact shift_sq_sub_ne_zero horb
  have hf2 : (ρ₀ - 1 / 2) ^ 2 - (starRingEnd ℂ) r ≠ 0 := by
    rw [← hzeq]; exact shift_sq_sub_conj_ne_zero horb
  exact (mul_ne_zero hf1 hf2) hreq

/-- The annihilator polynomial of a concatenated root list is the product. -/
theorem annPoly_append (L₁ L₂ : List ℂ) (ρ : ℂ) :
    AnnihilatorAssembly.annPoly (L₁ ++ L₂) ρ = AnnihilatorAssembly.annPoly L₁ ρ * AnnihilatorAssembly.annPoly L₂ ρ := by
  unfold AnnihilatorAssembly.annPoly
  rw [List.map_append, List.prod_append]

/-! ## The assembly over both zero sets -/

/-- **The assembly over the zeros of `ξ` and of `L(·, χ₋₄)`.** For a window `G` at level `x > 1` with
`Re Z_G(ρ₀) < 0` at a zero `ρ₀` of `ξ`, which annihilates the near zeros of both sets outside the orbit of `ρ₀`, and whose
far terms of both sets are bounded by `K · m_ρ/‖ρ‖²` with `K · (Σ_ξ + Σ_L) m_ρ/‖ρ‖² < −m_{ρ₀} Re Z_G(ρ₀)`:
`weilForm x G + weilFormChi x G < 0`. Proof path: the sign argument of `WeilCriterionK`. -/
theorem weilFormK_neg_of_annihilated_near_of_dominated_far (F : ChiZeroFamily)
    (x : ℝ) (hx : 1 < x) (G : ℝ → ℝ) (hG : IsWindow x G) (ρ₀' : XiZeros)
    (nearSet : Set XiZeros) (nearZ : Set F.Z)
    (hneg : (zeroTransform G ρ₀'.val).re < 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∈ nearSet → ρ' ∉ orbitSet ρ₀' → mellinWindow G ρ'.val = 0)
    (hannZ : ∀ z : F.Z, z ∈ nearZ → F.mult z ≠ 0 → F.val z ∉ orbit4 ρ₀'.val → mellinWindow G (F.val z) = 0)
    (Kfar : ℝ) (hKfar : 0 ≤ Kfar)
    (hfar : ∀ ρ' : XiZeros, ρ' ∉ nearSet →
      |(xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re| ≤ Kfar * zeroWeight ρ')
    (hfarZ : ∀ z : F.Z, z ∉ nearZ →
      |(F.mult z : ℝ) * (zeroTransform G (F.val z)).re| ≤ Kfar * ((F.mult z : ℝ) / ‖F.val z‖ ^ 2))
    (hdom : Kfar * ((∑' ρ' : XiZeros, zeroWeight ρ') + ∑' z, (F.mult z : ℝ) / ‖F.val z‖ ^ 2)
      < -((xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re)) :
    weilForm x G + weilFormChi x G < 0 := by
  classical
  -- the zeros of `ξ`
  obtain ⟨hsummable, heq⟩ := Assembly.explicit_formula_windows_weighted x hx G hG
  have hsplit := hsummable.tsum_eq_add_tsum_ite ρ₀'
  set t : ℝ := (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re with htdef
  set f : XiZeros → ℝ := fun ρ' =>
    if ρ' = ρ₀' then (0 : ℝ) else (xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re with hfdef
  have hsum2 : Summable f := by
    have h := hsummable.update ρ₀' (0 : ℝ)
    refine h.congr fun ρ' => ?_
    rw [Function.update_apply]
  have hle : ∀ ρ' : XiZeros, f ρ' ≤ Kfar * zeroWeight ρ' := by
    intro ρ'
    have hw : 0 ≤ Kfar * zeroWeight ρ' := mul_nonneg hKfar (zeroWeight_nonneg ρ')
    by_cases hρ : ρ' = ρ₀'
    · simp only [hfdef, if_pos hρ]; exact hw
    · simp only [hfdef, if_neg hρ]
      by_cases hnear : ρ' ∈ nearSet
      · by_cases horbit : ρ' ∈ orbitSet ρ₀'
        · have hre := zeroTransform_re_eq_of_mem_orbitSet G ρ₀' ρ' horbit
          have hxd : (0 : ℝ) ≤ (xiDivisor ρ'.val : ℝ) := xiDivisor_nonneg ρ'.val
          have : (xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re ≤ 0 := by
            rw [hre]
            exact mul_nonpos_of_nonneg_of_nonpos hxd hneg.le
          linarith
        · have h0 : zeroTransform G ρ'.val = 0 := by
            rw [zeroTransform_sq x G hG ρ'.val, hann ρ' hnear horbit]
            ring
          rw [h0]
          simpa using hw
      · exact le_trans (le_abs_self _) (hfar ρ' hnear)
  have hr : (∑' ρ' : XiZeros, f ρ') ≤ Kfar * ∑' ρ' : XiZeros, zeroWeight ρ' := by
    have := Summable.tsum_le_tsum hle hsum2 (summable_zeroWeight.mul_left Kfar)
    rwa [tsum_mul_left] at this
  have hweil : weilForm x G = t + ∑' ρ' : XiZeros, f ρ' := by
    rw [heq, hsplit]
  -- the zeros of `L(·, χ₋₄)`
  have hGt : RH.Thesis.IsWindow x G := thesis_of_isWindow hG
  have hchi : weilFormChi x G = ∑' z, (F.mult z : ℝ) * (zeroTransform G (F.val z)).re :=
    F.formula x hx G hGt
  have hsumZ : Summable fun z => (F.mult z : ℝ) * (zeroTransform G (F.val z)).re :=
    F.summable_term x hx G hGt
  have hleZ : ∀ z : F.Z,
      (F.mult z : ℝ) * (zeroTransform G (F.val z)).re ≤ Kfar * ((F.mult z : ℝ) / ‖F.val z‖ ^ 2) := by
    intro z
    have hw : 0 ≤ Kfar * ((F.mult z : ℝ) / ‖F.val z‖ ^ 2) :=
      mul_nonneg hKfar (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    by_cases hnear : z ∈ nearZ
    · by_cases hm : F.mult z = 0
      · have hz0 : (F.mult z : ℝ) * (zeroTransform G (F.val z)).re = 0 := by
          rw [hm, Nat.cast_zero, zero_mul]
        rw [hz0]; exact hw
      · by_cases horb : F.val z ∈ orbit4 ρ₀'.val
        · have hre := zeroTransform_re_eq_of_mem_orbit4 G horb
          have : (F.mult z : ℝ) * (zeroTransform G (F.val z)).re ≤ 0 := by
            rw [hre]
            exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
          linarith
        · have h0 : zeroTransform G (F.val z) = 0 := by
            rw [zeroTransform_sq x G hG (F.val z), hannZ z hnear hm horb]
            ring
          rw [h0, Complex.zero_re, mul_zero]
          exact hw
    · exact le_trans (le_abs_self _) (hfarZ z hnear)
  have hrZ : (∑' z, (F.mult z : ℝ) * (zeroTransform G (F.val z)).re)
      ≤ Kfar * ∑' z, (F.mult z : ℝ) / ‖F.val z‖ ^ 2 := by
    have := Summable.tsum_le_tsum hleZ hsumZ (F.summable_weight.mul_left Kfar)
    rwa [tsum_mul_left] at this
  rw [hweil, hchi]
  have hsplitK : Kfar * ((∑' ρ' : XiZeros, zeroWeight ρ') + ∑' z, (F.mult z : ℝ) / ‖F.val z‖ ^ 2)
      = Kfar * (∑' ρ' : XiZeros, zeroWeight ρ') + Kfar * ∑' z, (F.mult z : ℝ) / ‖F.val z‖ ^ 2 :=
    mul_add _ _ _
  linarith [hr, hrZ, hdom, hsplitK]

/-- Off the band `|Im ρ ∓ Im ρ₀| ≤ 1`, a detuning `|δ| ≤ 1/8` leaves the distance `≥ 7/8` from `±μ`, `μ = Im ρ₀ − δ`. -/
theorem far_of_not_near {ρ₀ : ℂ} {a γ : ℝ} (hdetabs : |detuning ρ₀ a| ≤ 1 / 8)
    (hn1 : 1 < |γ - ρ₀.im|) (hn2 : 1 < |γ + ρ₀.im|) :
    7 / 8 ≤ |γ + resFreq ρ₀ a| ∧ 7 / 8 ≤ |γ - resFreq ρ₀ a| := by
  have hres : resFreq ρ₀ a = ρ₀.im - detuning ρ₀ a := rfl
  constructor
  · have hrw : γ + resFreq ρ₀ a = (γ + ρ₀.im) - detuning ρ₀ a := by rw [hres]; ring
    rw [hrw]
    have h2 : |(γ + ρ₀.im) - detuning ρ₀ a| ≥ |γ + ρ₀.im| - |detuning ρ₀ a| := by
      linarith [abs_sub_abs_le_abs_sub (γ + ρ₀.im) (detuning ρ₀ a)]
    linarith [hn2, hdetabs, h2]
  · have hrw : γ - resFreq ρ₀ a = (γ - ρ₀.im) + detuning ρ₀ a := by rw [hres]; ring
    rw [hrw]
    have h2 : |(γ - ρ₀.im) + detuning ρ₀ a| ≥ |γ - ρ₀.im| - |detuning ρ₀ a| := by
      have := abs_sub_abs_le_abs_sub (γ - ρ₀.im) (-(detuning ρ₀ a))
      rw [abs_neg] at this
      have heq : (γ - ρ₀.im) - (-(detuning ρ₀ a)) = (γ - ρ₀.im) + detuning ρ₀ a := by ring
      rw [heq] at this
      linarith [this]
    linarith [hn1, hdetabs, h2]

/-- **The dressed taper window for `ζ_{ℚ(i)}`.** Given a root list `rs` whose dressing is real and non-zero at `ρ₀` and
which annihilates every band zero of `ξ` and every band zero of positive multiplicity of the family outside the orbit of
`ρ₀`, the dressed taper window at a small enough width makes `weilForm + weilFormChi` negative. Proof path: the window of
`WeilCriterionK`. -/
theorem exists_window_weilFormK_neg_taper_dressed (F : ChiZeroFamily)
    (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ)
    (hreal : (annihilatorPoly rs ρ₀).im = 0)
    (hne : annihilatorPoly rs ρ₀ ≠ 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∉ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) →
        (|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) → ((ρ'.val - 1 / 2) ^ 2) ∈ rs)
    (hannZ : ∀ z : F.Z, F.mult z ≠ 0 → F.val z ∉ orbit4 ρ₀ →
        (|(F.val z).im - ρ₀.im| ≤ 1 ∨ |(F.val z).im + ρ₀.im| ≤ 1) → ((F.val z - 1 / 2) ^ 2) ∈ rs) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧
      weilForm x (annihilatorOp rs g) + weilFormChi x (annihilatorOp rs g) < 0 := by
  classical
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2 := xiZero_abs_shift_le ρ₀'
  obtain ⟨Mt, hMt0, hMt⟩ := TaperDrift.taper_iteratedDeriv_uniform_bound
  set M : ℝ := |ρ₀.im| + 1 with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; have := abs_nonneg ρ₀.im; linarith
  set A₀ : ℝ := (annihilatorPoly rs ρ₀).re ^ 2 with hA₀def
  have hA₀pos : 0 < A₀ := by
    rw [hA₀def]
    have : (annihilatorPoly rs ρ₀).re ≠ 0 := by
      intro h0
      exact hne (Complex.ext h0 hreal)
    positivity
  set S : ℝ := (∑' ρ : XiZeros, zeroWeight ρ) + ∑' z, (F.mult z : ℝ) / ‖F.val z‖ ^ 2 with hSdef
  have hS0 : 0 ≤ S := add_nonneg (tsum_nonneg zeroWeight_nonneg)
    (tsum_nonneg fun z => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  -- the eventual conditions
  have hdel : (0:ℝ) < |ρ₀.re - 1 / 2| / (8 * Real.pi) := by
    have hπ := Real.pi_pos
    have : (0:ℝ) < |ρ₀.re - 1 / 2| := abs_pos.mpr hσ0
    positivity
  have hfarsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), farConst a M Mt rs * S < A₀ := by
    have hbase := (tendsto_farConst M hM Mt hMt0 rs).mul_const S
    rw [zero_mul] at hbase
    exact hbase.eventually_lt_const hA₀pos
  have hall := (eventually_taper_margin ρ₀ hσ hγ hstrip).and
    ((eventually_le_const hdel).and (eventually_pos_le_one.and hfarsmall))
  obtain ⟨a, hmarg, hadel, ⟨h0, h1⟩, hfs⟩ := hall.exists
  -- the window
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set x : ℝ := windowLevelAt (1 / a) with hxdef
  have hx1 : 1 < x := one_lt_windowLevelAt_inv a h0
  set g : ℝ → ℝ := taperWindow a μ x hx1 with hgdef
  have hgwin : IsWindow x g := isWindow_taperWindow _ _ _ _
  set G : ℝ → ℝ := annihilatorOp rs g with hGdef
  have hGwin : IsWindow x G := isWindow_annihilatorOp hgwin rs
  -- the detuning is small
  have hdetabs : |detuning ρ₀ a| ≤ 1 / 8 := by
    have hπ := Real.pi_pos
    have hdd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    rw [hdd, abs_div, abs_of_pos (by positivity : (0:ℝ) < Real.pi * a)]
    rw [div_le_iff₀ (abs_pos.mpr hσ0)]
    have hle : a ≤ |ρ₀.re - 1 / 2| / (8 * Real.pi) := hadel
    rw [le_div_iff₀ (by positivity)] at hle
    linarith [hle]
  have hμabs : |μ| ≤ M := by
    rw [hμdef, hMdef]
    have hres : resFreq ρ₀ a = ρ₀.im - detuning ρ₀ a := rfl
    rw [hres]
    calc |ρ₀.im - detuning ρ₀ a| ≤ |ρ₀.im| + |detuning ρ₀ a| := by
          simpa using abs_sub _ _
      _ ≤ |ρ₀.im| + 1 := by linarith [hdetabs]
  -- the margin at ρ₀, dressed
  have hzt_neg : (zeroTransform G ρ₀).re < 0 := by
    rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
    have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
    nlinarith [hA₀pos, hgneg]
  refine ⟨x, hx1, g, hgwin, ?_⟩
  refine weilFormK_neg_of_annihilated_near_of_dominated_far F x hx1 G hGwin ρ₀'
    {ρ' : XiZeros | |ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1}
    {z : F.Z | |(F.val z).im - ρ₀.im| ≤ 1 ∨ |(F.val z).im + ρ₀.im| ≤ 1}
    hzt_neg ?_ ?_ (farConst a M Mt rs) (farConst_nonneg a M hM Mt hMt0 rs h0) ?_ ?_ ?_
  · -- the near zeros of `ξ` are annihilated
    intro ρ' hnear horb
    exact mellinWindow_annihilatorOp_eq_zero hgwin (hann ρ' horb hnear)
  · -- the near zeros of the family are annihilated
    intro z hnear hm horb
    exact mellinWindow_annihilatorOp_eq_zero hgwin (hannZ z hm horb hnear)
  · -- the far zeros of `ξ`
    intro ρ' hnear
    have hnot : ¬(|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) := hnear
    push_neg at hnot
    obtain ⟨hfar1, hfar2⟩ := far_of_not_near hdetabs hnot.1 hnot.2
    exact far_term_le a h0 h1 μ M hM hμabs Mt hMt0 hMt rs ρ' hfar1 hfar2
  · -- the far zeros of the family
    intro z hnear
    have hnot : ¬(|(F.val z).im - ρ₀.im| ≤ 1 ∨ |(F.val z).im + ρ₀.im| ≤ 1) := hnear
    push_neg at hnot
    obtain ⟨hfar1, hfar2⟩ := far_of_not_near hdetabs hnot.1 hnot.2
    exact far_term_le_of_strip a h0 h1 μ M hM hμabs Mt hMt0 hMt rs (F.val z) (F.re_pos z) (F.re_lt_one z)
      (F.mult z) hfar1 hfar2
  · -- the domination inequality
    have hdressed : (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re ≤ -A₀ := by
      have hdiv : (1:ℝ) ≤ (xiDivisor ρ₀'.val : ℝ) := by
        exact_mod_cast xiDivisor_pos_of_zero ρ₀'.property
      have hre : (zeroTransform G ρ₀'.val).re = A₀ * (zeroTransform g ρ₀).re := by
        rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
      have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
      rw [hre]
      nlinarith [hdiv, hA₀pos, hgneg]
    linarith [hfs, hdressed]

/-- **The photon-free window for `ζ_{ℚ(i)}`.** For a zero family of `weilFormChi`, an off-line zero `ρ₀` of `ξ` gives a
window `G` with zero pole moment and `weilForm x G + weilFormChi x G < 0`: the dressing roots are the band zeros of `ξ`
and of the family outside the orbit of `ρ₀`, the pole point `¼` and a real phantom root. Proof path: `WeilCriterionK`. -/
theorem exists_photonFree_windowK_neg (F : ChiZeroFamily) (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2)
    (hγ : ρ₀.im ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilForm x G + weilFormChi x G < 0 := by
  classical
  have hR : (0:ℝ) ≤ 1 := by norm_num
  set L := AnnihilatorAssembly.rootListR 1 hR (⟨ρ₀, hξ⟩ : XiZeros) ++ rootListChi F ρ₀ with hL
  have hfac : (ρ₀ - 1 / 2) ^ 2 - 1 / 4 ≠ 0 := by
    intro h
    have hm : ρ₀ * (ρ₀ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hm with h1 | h1
    · exact hγ (by rw [h1]; simp)
    · exact hγ (by rw [sub_eq_zero.mp h1]; simp)
  have hc : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by
    rw [map_div₀, map_one]; congr 1; exact Complex.conj_ofReal 4
  have hq : AnnihilatorAssembly.annPoly ((1 / 4 : ℂ) :: L) ρ₀ ≠ 0 := by
    have hL0 : AnnihilatorAssembly.annPoly L ρ₀ ≠ 0 := by
      rw [hL, annPoly_append]
      exact mul_ne_zero (AnnihilatorAssembly.annPoly_rootListR_ne_zero 1 hR ρ₀ hξ)
        (annPoly_rootListChi_ne_zero F ρ₀)
    unfold AnnihilatorAssembly.annPoly at hL0 ⊢
    rw [List.map_cons, List.prod_cons, hc]
    exact mul_ne_zero (mul_ne_zero hfac hfac) hL0
  obtain ⟨r_φ, hreal, hne⟩ := AnnihilatorAssembly.exists_phantom_root ρ₀ hσ hγ ((1 / 4 : ℂ) :: L) hq
  obtain ⟨x, hx, g, hg, hneg⟩ := exists_window_weilFormK_neg_taper_dressed F ρ₀ hξ hσ hγ
    ((r_φ : ℂ) :: (1 / 4 : ℂ) :: L) hreal hne (by
      intro ρ' horb hband
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rw [hL]
      refine List.mem_append.mpr (Or.inl ?_)
      have hmem : ρ' ∈ AnnihilatorAssembly.bandSetR 1 (⟨ρ₀, hξ⟩ : XiZeros) \ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) := by
        refine ⟨?_, horb⟩
        show ρ' ∈ AnnihilatorAssembly.heightBandR 1 (⟨ρ₀, hξ⟩ : XiZeros)
          ∪ AnnihilatorAssembly.mirrorBandR 1 (⟨ρ₀, hξ⟩ : XiZeros)
        rcases hband with h | h
        · exact Set.mem_union_left _ h
        · refine Set.mem_union_right _ ?_
          show |(-ρ'.val.im) - ρ₀.im| ≤ 1
          have hrw : (-ρ'.val.im) - ρ₀.im = -(ρ'.val.im + ρ₀.im) := by ring
          rw [hrw, abs_neg]
          exact h
      simp only [AnnihilatorAssembly.rootListR]
      refine List.mem_map.mpr ⟨ρ', ?_, rfl⟩
      rw [Finset.mem_toList, Set.Finite.mem_toFinset]
      exact hmem) (by
      intro z hm horb hband
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rw [hL]
      exact List.mem_append.mpr (Or.inr (mem_rootListChi ⟨hm, hband, horb⟩)))
  exact ⟨x, hx, _, isWindow_annihilatorOp hg _,
    RiemannHypothesis.PhotonFree.poleMoment_annihilatorOp_eq_zero hg (by simp), hneg⟩

/-! ## `WeilCriterionK` and the door -/

/-- **`WeilCriterionK` from a zero family of `weilFormChi`** (the body of `RH.QiChain.WeilCriterionK`, verbatim): an
off-line zero `ρ` of `ξ` gives a window `G` at a level `x > 1` with `poleMoment G = 0` and `weilFormK x G < 0`. Proof path:
the hypothesis `WeilCriterionK` of the `ℚ(i)` door, reduced to the zero side of `L(·, χ₋₄)`. -/
theorem weilCriterionK_of_chiZeroFamily (F : ChiZeroFamily) :
    ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
      ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, RH.Thesis.IsWindow x G ∧ RH.Thesis.poleMoment G = 0 ∧
        weilFormK x G < 0 := by
  intro ρ hξ hσ hγ
  obtain ⟨x, hx, G, hG, hM, hneg⟩ := exists_photonFree_windowK_neg F ρ hξ hσ hγ
  exact ⟨x, hx, G, thesis_of_isWindow hG, hM, hneg⟩

/-- **`WeilCriterionK` from the explicit formula of `L(·, χ₋₄)`** (the body of `RH.QiChain.WeilCriterionK`, verbatim).
Proof path: the hypothesis `WeilCriterionK` of the `ℚ(i)` door, reduced to `ExplicitFormulaChi`. -/
theorem weilCriterionK_of_explicitFormulaChi (h : ExplicitFormulaChi) :
    ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
      ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, RH.Thesis.IsWindow x G ∧ RH.Thesis.poleMoment G = 0 ∧
        weilFormK x G < 0 :=
  weilCriterionK_of_chiZeroFamily (chiZeroFamily_of_explicitFormulaChi h)

/-- **The `ℚ(i)` door with `WeilCriterionK` discharged.** `ExplicitFormulaChi` and `PFLevelK` at every level `x > 1` give
Mathlib's RH: a zero of `ζ` with `½ < Re < 1` is an off-line zero of `ξ`, whose window is negative for `weilFormK`.
Proof path: the `ℚ(i)` route's door; its hypotheses are `ExplicitFormulaChi` and the levels. -/
theorem riemannHypothesis_of_pfLevelK_of_explicitFormulaChi (hEF : ExplicitFormulaChi)
    (hPF : ∀ x : ℝ, 1 < x → PFLevelK x) : _root_.RiemannHypothesis := by
  have hW := weilCriterionK_of_explicitFormulaChi hEF
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hz => ?_
  rcases lt_or_ge s.re 1 with h1 | h1
  · have hnt : RiemannHypothesis.IsNontrivialZero s := ⟨hz, by linarith, h1⟩
    have hxi : RiemannHypothesis.Xi.xi s = 0 := (RiemannHypothesis.Xi.xi_zero_iff s).mpr hnt
    obtain ⟨x, hx, G, hG, hG0, hneg⟩ := hW s hxi (ne_of_gt hs) (RiemannHypothesis.xiZero_im_ne_zero hxi)
    have := hPF x hx G hG hG0
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

end RH.WCK

#print axioms RH.WCK.annihilatorPolyBound_sq_le_of_strip
#print axioms RH.WCK.far_key_bound_of_strip
#print axioms RH.WCK.far_term_le_of_strip
#print axioms RH.WCK.zeroTransform_re_eq_of_mem_orbit4
#print axioms RH.WCK.shift_sq_sub_ne_zero
#print axioms RH.WCK.shift_sq_sub_conj_ne_zero
#print axioms RH.WCK.finite_nearZ
#print axioms RH.WCK.annPoly_rootListChi_ne_zero
#print axioms RH.WCK.weilFormK_neg_of_annihilated_near_of_dominated_far
#print axioms RH.WCK.exists_window_weilFormK_neg_taper_dressed
#print axioms RH.WCK.exists_photonFree_windowK_neg
#print axioms RH.WCK.weilCriterionK_of_chiZeroFamily
#print axioms RH.WCK.weilCriterionK_of_explicitFormulaChi
#print axioms RH.WCK.riemannHypothesis_of_pfLevelK_of_explicitFormulaChi
