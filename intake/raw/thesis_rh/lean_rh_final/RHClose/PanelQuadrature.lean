import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Brick 4d: the error of one quadrature panel, from Taylor's theorem

For a smooth `f` with `|f^{(k)}(c)| ≤ Bₖ` (`k ≤ D`) and `|f^{(D+1)}| ≤ B_{D+1}` on the panel `[c − r, c + r]`, and any nodes `yⱼ` and weights `ωⱼ` on `[−1, 1]`
with moment defects `|∫₋₁¹ y^k − ∑ⱼ ωⱼyⱼ^k| ≤ δₖ` (`k ≤ D`):
`|∫_{c−r}^{c+r} f − r∑ⱼ ωⱼ f(c + r yⱼ)| ≤ ∑_{k≤D} Bₖ r^{k+1} δₖ/k! + B_{D+1} r^{D+2}/(D+1)!·(2/(D+2) + ∑ⱼ|ωⱼ||yⱼ|^{D+1})`
(`panel_error`). The Taylor polynomial of degree `D` at `c` is integrated exactly on both sides up to the defects;
the remainder `|f(c+t) − T_D(t)| ≤ B_{D+1}|t|^{D+1}/(D+1)!` holds for `t` of either sign (`taylor_bound`: Mathlib's
Lagrange form `taylor_mean_remainder_lagrange_iteratedDeriv` for `t > 0`, reflection `iteratedDeriv_comp_neg` for
`t < 0`). Nodes and weights may be rational approximations of Gauss–Legendre ones: exactness is not assumed, the
defects are checked.

Reuse: Mathlib `Analysis/Calculus/Taylor`, `iteratedDerivWithin_eq_iteratedDeriv`, `integral_pow`.
Shown search (`trapezoid`, `Simpson`, `Newton.Cotes`, `Gauss.Legendre`, `quadrature`) over Mathlib, `RHClose`,
`RiemannHypothesis`, `ClassicalRH`, `PrimeNumberTheoremAnd`, `SpherePacking`: Mathlib's
`MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule.lean` (`trapezoidal_error_le`, second order — at `10⁻¹²` it
would need ~10⁶ nodes); `RHClose/GoldenHorizon{Variance,Covariance}Quadrature` are prime-sum limits, not rules. No
higher-order rule with an error bound exists in the corpora.
-/

namespace RHClose.PanelQuadrature

open Finset MeasureTheory intervalIntegral Set
open scoped Nat

noncomputable section

variable {f : ℝ → ℝ}

/-- The Taylor polynomial of degree `D` at `c`, evaluated at offset `t`. -/
def taylorPoly (f : ℝ → ℝ) (D : ℕ) (c t : ℝ) : ℝ :=
  ∑ k ∈ range (D + 1), iteratedDeriv k f c * t ^ k / k !

theorem contDiff_nat (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) : ContDiff ℝ n f :=
  hf.of_le (by exact_mod_cast le_top)

theorem taylor_right (hf : ContDiff ℝ (⊤ : ℕ∞) f) (D : ℕ) {B c r : ℝ}
    (hB : ∀ y ∈ Icc (c - r) (c + r), |iteratedDeriv (D + 1) f y| ≤ B) {t : ℝ} (ht : 0 < t) (htr : t ≤ r) :
    |f (c + t) - taylorPoly f D c t| ≤ B * t ^ (D + 1) / (D + 1)! := by
  have hlt : c < c + t := by linarith
  have hf' : ContDiffOn ℝ (D + 1) f (Icc c (c + t)) := by
    have := contDiff_nat hf (D + 1); exact_mod_cast this.contDiffOn
  obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hlt hf'
  have hpoly : taylorWithinEval f D (Icc c (c + t)) c (c + t) = taylorPoly f D c t := by
    rw [taylor_within_apply]
    unfold taylorPoly
    refine sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) ((contDiff_nat hf k).contDiffAt)
      (left_mem_Icc.mpr hlt.le)]
    simp only [smul_eq_mul, add_sub_cancel_left]
    field_simp
  have hx'' : x' ∈ Icc (c - r) (c + r) := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  rw [← hpoly, h, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (pow_pos ht _),
    abs_of_pos (by positivity : (0 : ℝ) < ((D + 1)! : ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB x' hx'') (by positivity)) (by positivity)

theorem taylor_bound (hf : ContDiff ℝ (⊤ : ℕ∞) f) (D : ℕ) {B c r : ℝ}
    (hB : ∀ y ∈ Icc (c - r) (c + r), |iteratedDeriv (D + 1) f y| ≤ B) {t : ℝ} (htr : |t| ≤ r) :
    |f (c + t) - taylorPoly f D c t| ≤ B * |t| ^ (D + 1) / (D + 1)! := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · set g : ℝ → ℝ := fun x => f (-x)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp contDiff_neg
    have hgB : ∀ y ∈ Icc (-c - r) (-c + r), |iteratedDeriv (D + 1) g y| ≤ B := by
      intro y hy
      rw [iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hB _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htr' : -t ≤ r := by rw [abs_of_neg ht] at htr; exact htr
    have h := taylor_right hg D hgB (neg_pos.mpr ht) htr'
    have h1 : g (-c + -t) = f (c + t) := by simp only [g]; ring_nf
    have h2 : taylorPoly g D (-c) (-t) = taylorPoly f D c t := by
      unfold taylorPoly
      refine sum_congr rfl fun k _ => ?_
      simp only [g]
      rw [iteratedDeriv_comp_neg, smul_eq_mul, neg_neg, neg_pow t k]
      have h11 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (iteratedDeriv k f c * t ^ k / k !) * h11
    rw [h1, h2] at h
    rw [abs_of_neg ht]
    exact h
  · subst ht
    have h0 : taylorPoly f D c 0 = f c := by
      unfold taylorPoly
      rw [sum_eq_single 0 (fun k _ hk => by simp [zero_pow hk]) (by simp)]
      simp
    rw [h0, add_zero, sub_self, abs_zero, zero_pow (by omega), mul_zero, zero_div]
  · rw [abs_of_pos ht] at htr ⊢; exact taylor_right hf D hB ht htr

theorem continuous_taylorPoly (f : ℝ → ℝ) (D : ℕ) (c : ℝ) : Continuous (taylorPoly f D c) := by
  unfold taylorPoly
  exact continuous_finset_sum _ fun k _ => (continuous_const.mul (continuous_pow k)).div_const _

/-- `∫_{−r}^{r} |t|^m = 2r^{m+1}/(m+1)`. -/
theorem integral_abs_pow_symm (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in (-r)..r, |t| ^ m = 2 * r ^ (m + 1) / (m + 1) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ m) volume a b :=
    fun a b => (continuous_abs.pow m).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (hi (-r) 0) (hi 0 r)]
  have h1 : ∫ t in (0 : ℝ)..r, |t| ^ m = ∫ t in (0 : ℝ)..r, t ^ m := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hr] at ht
    simp only [abs_of_nonneg ht.1]
  have h2 : ∫ t in (-r)..0, |t| ^ m = ∫ t in (0 : ℝ)..r, t ^ m := by
    have := integral_comp_neg (a := 0) (b := r) (fun t : ℝ => |t| ^ m)
    simp only [abs_neg, neg_zero] at this
    rw [← this, h1]
  rw [h1, h2, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero m), sub_zero]
  ring

/-- **The error of one panel.** -/
theorem panel_error (hf : ContDiff ℝ (⊤ : ℕ∞) f) (D : ℕ) (B : ℕ → ℝ)
    (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (hB : ∀ k ≤ D, |iteratedDeriv k f c| ≤ B k)
    (hBD : ∀ x ∈ Icc (c - r) (c + r), |iteratedDeriv (D + 1) f x| ≤ B (D + 1)) {n : ℕ}
    (y ω : Fin n → ℝ) (hy : ∀ j, |y j| ≤ 1) (δ : ℕ → ℝ)
    (hδ : ∀ k ≤ D, |(1 - (-1 : ℝ) ^ (k + 1)) / (k + 1) - ∑ j, ω j * y j ^ k| ≤ δ k) :
    |(∫ x in (c - r)..(c + r), f x) - r * ∑ j, ω j * f (c + r * y j)| ≤
      ∑ k ∈ range (D + 1), B k * r ^ (k + 1) * δ k / k ! +
        B (D + 1) * r ^ (D + 2) / (D + 1)! * (2 / (D + 2) + ∑ j, |ω j| * |y j| ^ (D + 1)) := by
  set P : ℝ → ℝ := taylorPoly f D c
  set R : ℝ → ℝ := fun t => f (c + t) - P t
  have hcont : Continuous f := (contDiff_nat hf 0).continuous
  have hPc : Continuous P := continuous_taylorPoly f D c
  have hRc : Continuous R := (hcont.comp (continuous_const.add continuous_id)).sub hPc
  have hRb : ∀ t, |t| ≤ r → |R t| ≤ B (D + 1) * |t| ^ (D + 1) / (D + 1)! :=
    fun t ht => taylor_bound hf D hBD ht
  -- the integral, shifted to `[−r, r]`
  have hshift : ∫ x in (c - r)..(c + r), f x = ∫ t in (-r)..r, f (c + t) := by
    rw [integral_comp_add_left (fun x => f x) c]; ring_nf
  have hsplitI : ∫ t in (-r)..r, f (c + t) = (∫ t in (-r)..r, P t) + ∫ t in (-r)..r, R t := by
    rw [← integral_add (hPc.intervalIntegrable _ _) (hRc.intervalIntegrable _ _)]
    congr 1; ext t; simp only [R]; ring
  have hPint : ∫ t in (-r)..r, P t =
      ∑ k ∈ range (D + 1), iteratedDeriv k f c / k ! * (r ^ (k + 1) * ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1))) := by
    simp only [P, taylorPoly]
    have hint : ∀ k ∈ range (D + 1), IntervalIntegrable (fun t : ℝ => iteratedDeriv k f c * t ^ k / (k ! : ℝ))
        volume (-r) r := fun k _ =>
      (by fun_prop : Continuous fun t : ℝ => iteratedDeriv k f c * t ^ k / (k ! : ℝ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finset_sum hint]
    refine sum_congr rfl fun k _ => ?_
    have : (fun t => iteratedDeriv k f c * t ^ k / k !) = fun t => (iteratedDeriv k f c / k !) * t ^ k := by
      ext t; ring
    rw [this, intervalIntegral.integral_const_mul, integral_pow, neg_pow r (k + 1)]
    ring
  -- the rule
  have hrule : r * ∑ j, ω j * f (c + r * y j) =
      ∑ k ∈ range (D + 1), iteratedDeriv k f c / k ! * (r ^ (k + 1) * ∑ j, ω j * y j ^ k) +
        r * ∑ j, ω j * R (r * y j) := by
    have hf' : ∀ j, f (c + r * y j) = P (r * y j) + R (r * y j) := fun j => by simp only [R]; ring
    simp only [hf', mul_add, sum_add_distrib, P, taylorPoly, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  rw [hshift, hsplitI, hPint, hrule]
  have key : (∑ k ∈ range (D + 1), iteratedDeriv k f c / k ! * (r ^ (k + 1) * ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1))) +
      ∫ t in (-r)..r, R t) -
      (∑ k ∈ range (D + 1), iteratedDeriv k f c / k ! * (r ^ (k + 1) * ∑ j, ω j * y j ^ k) +
        r * ∑ j, ω j * R (r * y j)) =
      ∑ k ∈ range (D + 1), iteratedDeriv k f c / k ! * r ^ (k + 1) *
          ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1) - ∑ j, ω j * y j ^ k) +
        ((∫ t in (-r)..r, R t) - r * ∑ j, ω j * R (r * y j)) := by
    rw [← sub_sub, add_sub_right_comm, ← sum_sub_distrib, add_sub_assoc]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k !), abs_of_nonneg (by positivity : 0 ≤ r ^ (k + 1))]
    have h1 := hB k hk'
    have h2 := hδ k hk'
    have hB0 : 0 ≤ B k := (abs_nonneg _).trans h1
    calc |iteratedDeriv k f c| / k ! * r ^ (k + 1) * |(1 - (-1 : ℝ) ^ (k + 1)) / (k + 1) - ∑ j, ω j * y j ^ k|
        ≤ B k / k ! * r ^ (k + 1) * δ k := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity))
            (by positivity)) h2 (abs_nonneg _) (by positivity)
      _ = B k * r ^ (k + 1) * δ k / k ! := by ring
  · have hB0 : 0 ≤ B (D + 1) := (abs_nonneg _).trans (hBD c ⟨by linarith, by linarith⟩)
    refine (abs_sub _ _).trans ?_
    have hI : |∫ t in (-r)..r, R t| ≤ B (D + 1) * r ^ (D + 2) / (D + 1)! * (2 / (D + 2)) := by
      have hle : -r ≤ r := by linarith
      have hgi : IntervalIntegrable (fun t : ℝ => B (D + 1) * |t| ^ (D + 1) / ((D + 1)! : ℝ)) volume (-r) r :=
        (by fun_prop : Continuous fun t : ℝ => B (D + 1) * |t| ^ (D + 1) / ((D + 1)! : ℝ)).intervalIntegrable _ _
      have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := R)
        (g := fun t : ℝ => B (D + 1) * |t| ^ (D + 1) / ((D + 1)! : ℝ)) hle
        (ae_of_all _ fun t ht => by
          rw [Real.norm_eq_abs]
          exact hRb t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) hgi
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      have : (fun t => B (D + 1) * |t| ^ (D + 1) / (D + 1)!) = fun t => (B (D + 1) / (D + 1)!) * |t| ^ (D + 1) := by
        ext t; ring
      rw [this, intervalIntegral.integral_const_mul, integral_abs_pow_symm (D + 1) hr]
      push_cast; ring
    have hS : |r * ∑ j, ω j * R (r * y j)| ≤
        B (D + 1) * r ^ (D + 2) / (D + 1)! * ∑ j, |ω j| * |y j| ^ (D + 1) := by
      rw [abs_mul, abs_of_nonneg hr]
      have : |∑ j, ω j * R (r * y j)| ≤ ∑ j, |ω j| * (B (D + 1) * |r * y j| ^ (D + 1) / (D + 1)!) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        have hry : |r * y j| ≤ r := by
          rw [abs_mul, abs_of_nonneg hr]; exact mul_le_of_le_one_right hr (hy j)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRb _ hry) (abs_nonneg _)
      calc r * |∑ j, ω j * R (r * y j)|
          ≤ r * ∑ j, |ω j| * (B (D + 1) * |r * y j| ^ (D + 1) / (D + 1)!) := mul_le_mul_of_nonneg_left this hr
        _ = B (D + 1) * r ^ (D + 2) / (D + 1)! * ∑ j, |ω j| * |y j| ^ (D + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg hr, mul_pow]; ring
    calc |∫ t in (-r)..r, R t| + |r * ∑ j, ω j * R (r * y j)|
        ≤ B (D + 1) * r ^ (D + 2) / (D + 1)! * (2 / (D + 2)) +
            B (D + 1) * r ^ (D + 2) / (D + 1)! * ∑ j, |ω j| * |y j| ^ (D + 1) := add_le_add hI hS
      _ = _ := by ring

end
end RHClose.PanelQuadrature

#print axioms RHClose.PanelQuadrature.taylor_bound
#print axioms RHClose.PanelQuadrature.integral_abs_pow_symm
#print axioms RHClose.PanelQuadrature.panel_error
