import ProjectedContinuum
import ProjectedMultiplierAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Development of the actual V298 integral multiplier dictionary.

`M w z = ∫_1^w kappa(w,u) u^z du` uses the literal continuum kernel `kappa`.
The denominator-cleared identity `D z * M w z = Apoly w z * w^z + Bpoly w z` is
proved for every complex `z` (including `0, -1/2, -1`) by the fundamental theorem
of calculus applied to an explicit primitive; no meromorphic division is used.
The common-mode exclusion then uses the algebraic theorem
`MultiplierAlgebra.actual_common_mode_eq_zero`.

This file asserts no Mellin continuation, no signed one-height inequality `H`
and no RH statement. Targeted compilation does not constitute proof acceptance.
-/

noncomputable section
open scoped Interval

namespace DesertTargetAudit.V298.Continuum

/-! ### Definitions -/

/-- The actual integral multiplier. -/
def M (w : ℝ) (z : ℂ) : ℂ := ∫ u in (1 : ℝ)..w, (kappa w u : ℂ) * (u : ℂ) ^ z

/-- The forced denominator. -/
def D (z : ℂ) : ℂ := z * (z + 1 / 2) * (z + 1) ^ 2

def Apoly (w : ℝ) (z : ℂ) : ℂ :=
  (A w : ℂ) * (z + 1 / 2) * (z + 1) ^ 2 -
    (L w : ℂ) * (Real.sqrt w : ℂ) * z * (z + 1) ^ 2 -
    (beta w : ℂ) * (w : ℂ) * z * (z + 1 / 2) *
      ((1 - (L w : ℂ) / ((w : ℂ) - 1)) * (z + 1) - 1)

def Bpoly (w : ℝ) (z : ℂ) : ℂ :=
  -(A w : ℂ) * (z + 1 / 2) * (z + 1) ^ 2 +
    (L w : ℂ) * z * (z + 1) ^ 2 -
    (beta w : ℂ) * z * (z + 1 / 2) *
      (((w : ℂ) * (L w : ℂ) / ((w : ℂ) - 1) - 1) * (z + 1) + 1)

/-- Coefficients of the denominator-cleared primitive. -/
def mc1 (w : ℝ) (z : ℂ) : ℂ := (A w : ℂ) * (z + 1 / 2) * (z + 1) ^ 2
def mc2 (w : ℝ) (z : ℂ) : ℂ := (L w : ℂ) * z * (z + 1) ^ 2
def mc3 (w : ℝ) (z : ℂ) : ℂ := (beta w : ℂ) * z * (z + 1 / 2) * (z + 1)
def mc4 (w : ℝ) (z : ℂ) : ℂ :=
  (beta w : ℂ) * z * (z + 1 / 2) * (1 + (mean w : ℂ) * (z + 1))

/-- Real-variable cofactor of `u^z` in the primitive. -/
def mPrimQ (w : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  mc1 w z - mc2 w z * (Real.sqrt u : ℂ) - mc3 w z * ((Real.log u : ℂ) * (u : ℂ)) +
    mc4 w z * (u : ℂ)

/-- The primitive `P_z(u)`; its `u`-derivative is `D z * kappa w u * u^z`. -/
def mPrim (w : ℝ) (z : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ z * mPrimQ w z u

/-! ### Positive-real complex powers -/

theorem ofReal_cpow_eq_exp (z : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ z = Complex.exp ((Real.log y : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.ofReal_log hy.le]

theorem cpow_hasDerivAt (z : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) ((u : ℂ) ^ z * (((u⁻¹ : ℝ) : ℂ) * z)) u := by
  have h := (((Real.hasDerivAt_log hu.ne').ofReal_comp).mul_const z).cexp
  rw [← ofReal_cpow_eq_exp z hu] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hu] with y hy
  exact ofReal_cpow_eq_exp z hy

/-- Positive real base convention: `4^z = (2^z)^2`. -/
theorem four_cpow_eq_sq (z : ℂ) : ((4 : ℝ) : ℂ) ^ z = (((2 : ℝ) : ℂ) ^ z) ^ 2 := by
  rw [ofReal_cpow_eq_exp z (by norm_num : (0 : ℝ) < 4),
    ofReal_cpow_eq_exp z (by norm_num : (0 : ℝ) < 2),
    MultiplierAlgebra.log_four_eq_two_log_two, sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### Continuity and integrability on `[1, w]` -/

theorem pos_of_mem_uIcc {w x : ℝ} (hw : 0 < w) (hx : x ∈ Set.uIcc (1 : ℝ) w) : 0 < x := by
  rcases Set.mem_uIcc.mp hx with h | h
  · linarith [h.1]
  · linarith [h.1]

theorem kappa_continuousAt (w : ℝ) {x : ℝ} (hx : 0 < x) : ContinuousAt (kappa w) x := by
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h1 : ContinuousAt (fun y : ℝ => A w / y) x :=
    continuousAt_const.div (continuousAt_id' x) hx.ne'
  have h2 : ContinuousAt (fun y : ℝ => L w / Real.sqrt y) x :=
    continuousAt_const.div Real.continuous_sqrt.continuousAt hsx
  have h3 : ContinuousAt (fun y : ℝ => beta w * (Real.log y - mean w)) x :=
    continuousAt_const.fun_mul ((Real.continuousAt_log hx.ne').sub continuousAt_const)
  exact (h1.sub h2).sub h3

theorem integrand_continuousAt (w : ℝ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun u : ℝ => (kappa w u : ℂ) * (u : ℂ) ^ z) x :=
  (Complex.continuous_ofReal.continuousAt.comp (kappa_continuousAt w hx)).fun_mul
    (cpow_hasDerivAt z hx).continuousAt

theorem kappa_cpow_intervalIntegrable {w : ℝ} (hw : 0 < w) (z : ℂ) :
    IntervalIntegrable (fun u : ℝ => (kappa w u : ℂ) * (u : ℂ) ^ z)
      MeasureTheory.volume 1 w := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (integrand_continuousAt w z (pos_of_mem_uIcc hw hx)).continuousWithinAt

/-! ### The denominator-cleared primitive -/

theorem prim_hasDerivAt (w : ℝ) (z : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (mPrim w z) (D z * ((kappa w u : ℂ) * (u : ℂ) ^ z)) u := by
  have hE := cpow_hasDerivAt z hu
  have hs : HasDerivAt (fun y : ℝ => ((Real.sqrt y : ℝ) : ℂ))
      (((1 / (2 * Real.sqrt u) : ℝ)) : ℂ) u :=
    (Real.hasDerivAt_sqrt hu.ne').ofReal_comp
  have hl : HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu.ne').ofReal_comp
  have hid : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) ((1 : ℝ) : ℂ) u :=
    (hasDerivAt_id' u).ofReal_comp
  have hQ : HasDerivAt (mPrimQ w z)
      (0 - mc2 w z * (((1 / (2 * Real.sqrt u) : ℝ)) : ℂ) -
        mc3 w z * (((u⁻¹ : ℝ) : ℂ) * (u : ℂ) + ((Real.log u : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) +
        mc4 w z * ((1 : ℝ) : ℂ)) u :=
    (((hasDerivAt_const (x := u) (c := mc1 w z)).fun_sub (hs.const_mul (mc2 w z))).fun_sub
      ((hl.fun_mul hid).const_mul (mc3 w z))).fun_add (hid.const_mul (mc4 w z))
  refine (hE.fun_mul hQ).congr_deriv ?_
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsc : ((Real.sqrt u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu.ne'
  have hU : ((u : ℝ) : ℂ) = ((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu.le]
  simp only [mPrimQ, kappa, D, mc1, mc2, mc3, mc4]
  push_cast
  generalize ((u : ℝ) : ℂ) ^ z = E
  rw [hU]
  field_simp
  ring

theorem mPrim_one (w : ℝ) (z : ℂ) : mPrim w z 1 = mc1 w z - mc2 w z + mc4 w z := by
  rw [mPrim, mPrimQ, Complex.ofReal_one, Complex.one_cpow, Real.sqrt_one, Real.log_one,
    Complex.ofReal_zero, Complex.ofReal_one]
  ring

theorem mPrim_boundary {w : ℝ} (hw : 1 < w) (z : ℂ) :
    mPrim w z w - mPrim w z 1 = Apoly w z * (w : ℂ) ^ z + Bpoly w z := by
  have hwc : (w : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hw).ne'
  have hwt : ((w : ℂ) - 1) * ((w : ℂ) - 1)⁻¹ = 1 := mul_inv_cancel₀ hwc
  rw [mPrim_one, mPrim, mPrimQ]
  simp only [Apoly, Bpoly, mc1, mc2, mc3, mc4, mean, L]
  push_cast
  linear_combination
    ((w : ℂ) ^ z * (beta w : ℂ) * (w : ℂ) * z * (z + 1 / 2) * (z + 1) *
      (Real.log w : ℂ)) * hwt

/-! ### Target 1: the all-`z` denominator-cleared FTC identity -/

theorem D_mul_M_of_one_lt {w : ℝ} (hw : 1 < w) (z : ℂ) :
    D z * M w z = Apoly w z * (w : ℂ) ^ z + Bpoly w z := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hftc : ∫ u in (1 : ℝ)..w, D z * ((kappa w u : ℂ) * (u : ℂ) ^ z) =
      mPrim w z w - mPrim w z 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => prim_hasDerivAt w z (pos_of_mem_uIcc hw0 hx))
      ((kappa_cpow_intervalIntegrable hw0 z).const_mul (D z))
  calc D z * M w z =
        ∫ u in (1 : ℝ)..w, D z * ((kappa w u : ℂ) * (u : ℂ) ^ z) :=
          (intervalIntegral.integral_const_mul (D z)
            (fun u : ℝ => (kappa w u : ℂ) * (u : ℂ) ^ z)).symm
    _ = mPrim w z w - mPrim w z 1 := hftc
    _ = Apoly w z * (w : ℂ) ^ z + Bpoly w z := mPrim_boundary hw z

theorem one_lt_of_width {w : ℝ} (hw : w = 2 ∨ w = 4) : 1 < w := by
  rcases hw with rfl | rfl <;> norm_num

theorem M_intervalIntegrable {w : ℝ} (hw : w = 2 ∨ w = 4) (z : ℂ) :
    IntervalIntegrable (fun u : ℝ => (kappa w u : ℂ) * (u : ℂ) ^ z)
      MeasureTheory.volume 1 w :=
  kappa_cpow_intervalIntegrable (by linarith [one_lt_of_width hw]) z

theorem D_mul_M {w : ℝ} (hw : w = 2 ∨ w = 4) (z : ℂ) :
    D z * M w z = Apoly w z * (w : ℂ) ^ z + Bpoly w z :=
  D_mul_M_of_one_lt (one_lt_of_width hw) z

/-! ### Target 2: literal coefficient match with the algebra -/

theorem V_mul_beta {w : ℝ} (hV : V w ≠ 0) : V w * beta w = B w := by
  rw [beta, mul_div_assoc', mul_comm, mul_div_assoc, div_self hV, mul_one]

theorem widthVariance_ofReal (w : ℝ) :
    MultiplierAlgebra.widthVariance (w : ℂ) (L w : ℂ) = (V w : ℂ) := by
  simp only [MultiplierAlgebra.widthVariance, V]
  push_cast
  ring

theorem widthCovariance_ofReal (w : ℝ) :
    MultiplierAlgebra.widthCovariance (L w : ℂ) (Real.sqrt w : ℂ) = (B w : ℂ) := by
  simp only [MultiplierAlgebra.widthCovariance, B]
  push_cast
  ring

theorem A_ofReal (w : ℝ) : (A w : ℂ) = 2 * ((Real.sqrt w : ℂ) - 1) := by
  simp only [A]
  push_cast
  ring

theorem V_mul_Apoly {w : ℝ} (hV : V w ≠ 0) (z : ℂ) :
    (V w : ℂ) * Apoly w z =
      MultiplierAlgebra.widthAhat (w : ℂ) (L w : ℂ) (Real.sqrt w : ℂ) z := by
  have hVB : (V w : ℂ) * (beta w : ℂ) = (B w : ℂ) := by
    rw [← Complex.ofReal_mul, V_mul_beta hV]
  rw [MultiplierAlgebra.widthAhat, widthVariance_ofReal, widthCovariance_ofReal, ← hVB,
    Apoly, A_ofReal]
  ring

theorem V_mul_Bpoly {w : ℝ} (hV : V w ≠ 0) (z : ℂ) :
    (V w : ℂ) * Bpoly w z =
      MultiplierAlgebra.widthBhat (w : ℂ) (L w : ℂ) (Real.sqrt w : ℂ) z := by
  have hVB : (V w : ℂ) * (beta w : ℂ) = (B w : ℂ) := by
    rw [← Complex.ofReal_mul, V_mul_beta hV]
  rw [MultiplierAlgebra.widthBhat, widthVariance_ofReal, widthCovariance_ofReal, ← hVB,
    Bpoly, A_ofReal]
  ring

/-- Actual dictionary at the literal widths, with `V_pos` retained. -/
theorem V_D_mul_M {w : ℝ} (hw : w = 2 ∨ w = 4) (z : ℂ) :
    (V w : ℂ) * (D z * M w z) =
      MultiplierAlgebra.widthAhat (w : ℂ) (L w : ℂ) (Real.sqrt w : ℂ) z * (w : ℂ) ^ z +
        MultiplierAlgebra.widthBhat (w : ℂ) (L w : ℂ) (Real.sqrt w : ℂ) z := by
  rw [D_mul_M hw z, ← V_mul_Apoly (V_pos hw).ne' z, ← V_mul_Bpoly (V_pos hw).ne' z]
  ring

/-! ### Target 3: common-mode exclusion for the actual multipliers -/

theorem common_mode_eq_zero {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re)
    (h2 : M 2 z = 0) (h4 : M 4 z = 0) : z = 0 := by
  have e2 := V_D_mul_M (w := 2) (Or.inl rfl) z
  have e4 := V_D_mul_M (w := 4) (Or.inr rfl) z
  rw [h2, mul_zero, mul_zero] at e2
  rw [h4, mul_zero, mul_zero, four_cpow_eq_sq] at e4
  simp only [L, Complex.ofReal_ofNat] at e2 e4
  exact MultiplierAlgebra.actual_common_mode_eq_zero hz e2.symm e4.symm

/-- Codex-aligned name for the common-zero exclusion (open band). -/
theorem common_zero {z : ℂ} (hRe : -1 / 2 < z.re) (h2 : M 2 z = 0) (h4 : M 4 z = 0) :
    z = 0 :=
  common_mode_eq_zero (by linarith) h2 h4

/-! ### Target 4: entireness of `M w` by differentiation under the integral -/

theorem M_hasDerivAt {w : ℝ} (hw : 1 < w) (z₀ : ℂ) :
    HasDerivAt (M w)
      (∫ t in (1 : ℝ)..w, (kappa w t : ℂ) * ((t : ℂ) ^ z₀ * (Real.log t : ℂ))) z₀ := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hpos : ∀ t ∈ Ι (1 : ℝ) w, 1 < t ∧ t ≤ w := by
    intro t ht
    rcases Set.mem_uIoc.mp ht with h | h
    · exact h
    · exfalso
      linarith [h.1, h.2]
  have hmeas : ∀ᶠ x in nhds z₀, MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => (kappa w t : ℂ) * (t : ℂ) ^ x)
      (MeasureTheory.volume.restrict (Ι (1 : ℝ) w)) :=
    Filter.Eventually.of_forall fun x =>
      ContinuousOn.aestronglyMeasurable
        (fun t ht => (integrand_continuousAt w x
          (by linarith [(hpos t ht).1])).continuousWithinAt)
        measurableSet_uIoc
  have hint : IntervalIntegrable (fun t : ℝ => (kappa w t : ℂ) * (t : ℂ) ^ z₀)
      MeasureTheory.volume 1 w :=
    kappa_cpow_intervalIntegrable hw0 z₀
  have hcont' : ∀ t : ℝ, 0 < t → ContinuousAt
      (fun t : ℝ => (kappa w t : ℂ) * ((t : ℂ) ^ z₀ * (Real.log t : ℂ))) t :=
    fun t ht =>
      (Complex.continuous_ofReal.continuousAt.comp (kappa_continuousAt w ht)).fun_mul
        ((cpow_hasDerivAt z₀ ht).continuousAt.fun_mul
          (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')))
  have hmeas' : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => (kappa w t : ℂ) * ((t : ℂ) ^ z₀ * (Real.log t : ℂ)))
      (MeasureTheory.volume.restrict (Ι (1 : ℝ) w)) :=
    ContinuousOn.aestronglyMeasurable
      (fun t ht => (hcont' t (by linarith [(hpos t ht).1])).continuousWithinAt)
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι (1 : ℝ) w →
      ∀ x ∈ Metric.ball z₀ 1,
        ‖(kappa w t : ℂ) * ((t : ℂ) ^ x * (Real.log t : ℂ))‖ ≤
          ‖(kappa w t : ℂ)‖ * (w ^ (|z₀.re| + 1) * ‖Real.log t‖) := by
    refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    obtain ⟨h1t, htw⟩ := hpos t ht
    have ht0 : 0 < t := by linarith
    have hre : x.re ≤ |z₀.re| + 1 := by
      have hd : ‖x - z₀‖ < 1 := by
        have h := Metric.mem_ball.mp hx
        rwa [Complex.dist_eq] at h
      have h1 := Complex.abs_re_le_norm (x - z₀)
      rw [Complex.sub_re] at h1
      have h2 := le_abs_self z₀.re
      have h3 := le_abs_self (x.re - z₀.re)
      linarith
    have hpow : ‖(t : ℂ) ^ x‖ ≤ w ^ (|z₀.re| + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      calc t ^ x.re ≤ t ^ (|z₀.re| + 1) := Real.rpow_le_rpow_of_exponent_le h1t.le hre
        _ ≤ w ^ (|z₀.re| + 1) := Real.rpow_le_rpow ht0.le htw (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real (Real.log t)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (norm_nonneg _)
  have hbint : IntervalIntegrable
      (fun t : ℝ => ‖(kappa w t : ℂ)‖ * (w ^ (|z₀.re| + 1) * ‖Real.log t‖))
      MeasureTheory.volume 1 w := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 := pos_of_mem_uIcc hw0 ht
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (kappa_continuousAt w ht0)).norm.fun_mul
        (continuousAt_const.fun_mul (Real.continuousAt_log ht0.ne').norm)).continuousWithinAt
  have hdiff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι (1 : ℝ) w →
      ∀ x ∈ Metric.ball z₀ 1,
        HasDerivAt (fun x : ℂ => (kappa w t : ℂ) * (t : ℂ) ^ x)
          ((kappa w t : ℂ) * ((t : ℂ) ^ x * (Real.log t : ℂ))) x := by
    refine Filter.Eventually.of_forall (fun t ht x _ => ?_)
    have ht0 : 0 < t := by linarith [(hpos t ht).1]
    have hc := (Complex.hasStrictDerivAt_const_cpow (x := (t : ℂ)) (y := x)
      (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))).hasDerivAt
    rw [← Complex.ofReal_log ht0.le] at hc
    exact hc.const_mul _
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hmeas hint hmeas' hbound hbint hdiff).2

theorem M_differentiable {w : ℝ} (hw : 1 < w) : Differentiable ℂ (M w) :=
  fun z₀ => (M_hasDerivAt hw z₀).differentiableAt

theorem M_differentiable_actual {w : ℝ} (hw : w = 2 ∨ w = 4) : Differentiable ℂ (M w) :=
  M_differentiable (one_lt_of_width hw)

/-- Codex-aligned name for entireness at the literal widths. -/
theorem differentiable_M {w : ℝ} (hw : w = 2 ∨ w = 4) : Differentiable ℂ (M w) :=
  M_differentiable_actual hw

end DesertTargetAudit.V298.Continuum
