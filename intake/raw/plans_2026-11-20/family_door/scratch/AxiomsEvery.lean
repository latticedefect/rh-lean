import Vendor.Whole.Nov20.GzDoor
import Vendor.Whole.Nov20.AlpoClose
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Theorems.Thm_RH_OneSided_landau_core_Z
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_real
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# FamilyDoor — Landau's one-sided door for a weighted family of Dirichlet characters

For a real bounded sequence `c`, the Riesz sum `Σ_{n≤x} Λ(n) c(n) (x/n − 1)`, corrected by `− a x log x + A x`, has
Mellin transform `(L(Λc, s)/s − a/(s−1))/(s−1) + A/(s−1)`. When `L(Λc, s) = −Z′/Z(s) + a/(s−1)` for an entire `Z` and the
linear terms cancel the pole at `s = 1`, a one-sided bound `σ · (sum) ≤ C x^{1/2+ε}` for every `ε` makes `Z` zero-free on
`Re s > 1/2` (`ne_zero_of_coeff_bound`). The family case takes `c = a₀ + Σ aᵢ · 2 Re χᵢ` and
`Z = zetaReg^{a₀} · Π (L(χᵢ) L(χᵢ⁻¹))^{aᵢ}` (`riemannHypothesis_of_Gm_bound`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.FamilyDoor

open MeasureTheory Set Filter Topology ComplexConjugate
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided RH.GzDoor
open scoped ArithmeticFunction

/-! ## A real coefficient sequence against `Λ` -/

section Coeff

variable (c : ℕ → ℝ)

/-- `Σ_{n≤t} Λ(n) c(n)`. -/
def chebC (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Λ n : ℝ) * c n

/-- The complex coefficients `Λ(n) c(n)`. -/
def gC : ℕ → ℂ := fun n => (((Λ n : ℝ) * c n : ℝ) : ℂ)

/-- `Σ_{n≤x} Λ(n) c(n) (x/n − 1)`. -/
def SC (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * c n * (x / n - 1)

theorem psum_gC (t : ℝ) : psum (gC c) t = (chebC c t : ℂ) := by
  simp [psum, gC, chebC]

theorem measurable_chebC : Measurable (chebC c) := by
  have : chebC c = fun t => (psum (gC c) t).re := funext fun t => by rw [psum_gC]; simp
  rw [this]; exact Complex.measurable_re.comp (measurable_psum _)

variable {c}

theorem abs_chebC_le {M : ℝ} (hc : ∀ n, |c n| ≤ M) (t : ℝ) : |chebC c t| ≤ M * cheb t := by
  unfold chebC cheb
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc n) ArithmeticFunction.vonMangoldt_nonneg

theorem abs_chebC_le_sq {M : ℝ} (hc : ∀ n, |c n| ≤ M) {t : ℝ} (ht : 1 ≤ t) : |chebC c t| ≤ M * t ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  exact (abs_chebC_le hc t).trans (mul_le_mul_of_nonneg_left (cheb_le_sq ht) hM)

variable (c)

/-- `(Σ_{n≤t} Λ(n) c(n) − a t)/t²` for `t ≥ 1`, and `0` below. -/
def eC (a : ℝ) (t : ℝ) : ℝ := if 1 ≤ t then (chebC c t - a * t) / t ^ 2 else 0

theorem measurable_eC (a : ℝ) : Measurable (eC c a) := by
  unfold eC
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact ((measurable_chebC c).sub (measurable_const.mul measurable_id)).div (measurable_id.pow_const 2)

variable {c}

theorem abs_eC_le {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a t : ℝ) : |eC c a t| ≤ M + |a| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  unfold eC
  split_ifs with ht
  · have hp : 0 < t ^ 2 := by positivity
    have h1 := abs_chebC_le_sq hc ht
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have ht0 : (0 : ℝ) ≤ t := by linarith
    calc |chebC c t - a * t| ≤ |chebC c t| + |a| * t := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg ht0]
      _ ≤ M * t ^ 2 + |a| * t ^ 2 := by
          have : |a| * t ≤ |a| * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a)
          linarith
      _ = (M + |a|) * t ^ 2 := by ring
  · simp only [abs_zero]; positivity

theorem intervalIntegrable_eC {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a u v : ℝ) :
    IntervalIntegrable (eC c a) volume u v := by
  refine (intervalIntegrable_const (c := M + |a|)).mono_fun (measurable_eC c a).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  show ‖eC c a t‖ ≤ ‖M + |a|‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (abs_eC_le hc a t))]
  exact abs_eC_le hc a t

theorem abs_integral_eC_le {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in (1 : ℝ)..x, eC c a t| ≤ (M + |a|) * (x - 1) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := x) (C := M + |a|) (f := eC c a)
    (fun t _ => by simpa [Real.norm_eq_abs] using abs_eC_le hc a t)
  simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1), mul_comm] using this

variable (c)

/-- `x (∫₁^x eC + A)`, equal to the corrected Riesz sum for `x ≥ 1` (`SC_eq_GintC`). -/
def GintC (a A x : ℝ) : ℝ := x * ((∫ t in (1 : ℝ)..x, eC c a t) + A)

variable {c}

theorem continuous_GintC {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ) : Continuous (GintC c a A) :=
  continuous_id.mul (((intervalIntegral.continuous_primitive (intervalIntegrable_eC hc a) 1)).add continuous_const)

theorem abs_GintC_le {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |GintC c a A x| ≤ (M + |a| + |A|) * x ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  unfold GintC
  have hI := abs_integral_eC_le hc a hx
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
  have hB : 0 ≤ M + |a| := by positivity
  have : |(∫ t in (1 : ℝ)..x, eC c a t) + A| ≤ (M + |a| + |A|) * x := by
    calc _ ≤ |∫ t in (1 : ℝ)..x, eC c a t| + |A| := abs_add_le _ _
      _ ≤ (M + |a|) * (x - 1) + |A| := by linarith
      _ ≤ (M + |a| + |A|) * x := by nlinarith [abs_nonneg A]
  calc x * |(∫ t in (1 : ℝ)..x, eC c a t) + A| ≤ x * ((M + |a| + |A|) * x) :=
        mul_le_mul_of_nonneg_left this (by linarith)
    _ = (M + |a| + |A|) * x ^ 2 := by ring

theorem sum_Icc_zero_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (Λ k : ℝ) * c k = ∑ k ∈ Finset.Icc 1 n, (Λ k : ℝ) * c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc]
  simp

/-- Abel summation: `Σ_{n≤x} Λ(n) c(n) (x/n − 1) = x ∫₁^x (eC(t) + a/t) dt` for `x ≥ 1`. -/
theorem SC_eq_integral (a : ℝ) {x : ℝ} (hx : 1 ≤ x) : SC c x = x * ∫ t in (1 : ℝ)..x, (eC c a t + a * t⁻¹) := by
  have hx0 : 0 < x := by linarith
  set f : ℝ → ℝ := fun t => x / t - 1 with hf
  have hderiv : ∀ t : ℝ, t ≠ 0 → HasDerivAt f (-(x / t ^ 2)) t := by
    intro t ht
    have h := ((hasDerivAt_inv ht).const_mul x).sub_const (1 : ℝ)
    have e : f = fun t => x * t⁻¹ - 1 := by funext t; simp [hf, div_eq_mul_inv]
    rw [e]; exact h.congr_deriv (by rw [div_eq_mul_inv]; ring)
  have hdiff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ f t := fun t ht =>
    (hderiv t (by linarith [ht.1] : (0 : ℝ) < t).ne').differentiableAt
  have hdf : Set.EqOn (deriv f) (fun t => -(x / t ^ 2)) (Set.Icc 1 x) := fun t ht =>
    (hderiv t (by linarith [ht.1] : (0 : ℝ) < t).ne').deriv
  have hint : IntegrableOn (deriv f) (Set.Icc 1 x) := by
    refine IntegrableOn.congr_fun ?_ hdf.symm measurableSet_Icc
    refine ContinuousOn.integrableOn_Icc ?_
    refine (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_).neg
    have : (0 : ℝ) < t := by linarith [ht.1]
    exact pow_ne_zero 2 this.ne'
  have hab := sum_mul_eq_sub_sub_integral_mul (fun k => (Λ k : ℝ) * c k) zero_le_one hx hdiff hint
  rw [Nat.floor_one] at hab
  have hfx : f x = 0 := by simp [hf, div_self hx0.ne']
  have h01 : ∑ k ∈ Finset.Icc 0 1, (Λ k : ℝ) * c k = 0 := by
    simp [Finset.sum_Icc_succ_top, ArithmeticFunction.vonMangoldt_apply_one]
  rw [hfx, h01, zero_mul, mul_zero, sub_zero, zero_sub] at hab
  have hn1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hL : ∑ k ∈ Finset.Ioc 1 ⌊x⌋₊, f k * ((Λ k : ℝ) * c k) = SC c x := by
    unfold SC
    rw [Finset.Icc_eq_cons_Ioc hn1, Finset.sum_cons, ArithmeticFunction.vonMangoldt_apply_one]
    simp only [Nat.cast_one, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k _ => by simp [hf]; ring
  rw [← hL, hab, intervalIntegral.integral_of_le hx, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have ht1 : 1 ≤ t := ht.1.le
  have ht0 : 0 < t := by linarith
  rw [hdf ⟨ht1, ht.2⟩, sum_Icc_zero_eq]
  simp only [eC, if_pos ht1]
  change -(-(x / t ^ 2) * chebC c t) = x * ((chebC c t - a * t) / t ^ 2 + a * t⁻¹)
  field_simp
  ring

/-- `Σ_{n≤x} Λ(n) c(n)(x/n − 1) − a x log x + A x = x (∫₁^x eC + A)` for `x ≥ 1`. -/
theorem SC_eq_GintC {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    SC c x - a * x * Real.log x + A * x = GintC c a A x := by
  have hx0 : 0 < x := by linarith
  have hinv : IntervalIntegrable (fun t : ℝ => a * t⁻¹) volume 1 x := by
    refine (intervalIntegral.intervalIntegrable_inv (fun t ht => ?_) continuousOn_id).const_mul a
    have : (1 : ℝ) ≤ t := by
      rcases Set.mem_uIcc.1 ht with h | h
      · exact h.1
      · linarith [h.1, h.2]
    exact (by linarith : (0 : ℝ) < t).ne'
  unfold GintC
  rw [SC_eq_integral a hx, intervalIntegral.integral_add (intervalIntegrable_eC hc a 1 x) hinv,
    intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hx0, div_one]
  ring

/-! ## The Mellin transform of the reader -/

variable (c)

/-- The reader `x^{−1/2} · x (∫₁^x eC + A)`. -/
def rC (a A x : ℝ) : ℝ := GintC c a A x * x ^ (-(1 / 2 : ℝ))

variable {c}

theorem cpow_GintC (a A : ℝ) {s : ℂ} {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (-s - 1 / 2) * ((rC c a A x : ℝ) : ℂ)
      = (x : ℂ) ^ (-s) * (((∫ t in (1 : ℝ)..x, eC c a t) : ℝ) : ℂ) + (A : ℂ) * (x : ℂ) ^ (-s) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  unfold rC GintC
  generalize (∫ t in (1 : ℝ)..x, eC c a t) = I
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx.le]
  push_cast
  have h1 : (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ)) = (x : ℂ) ^ (-s) := by
    calc (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ))
        = (x : ℂ) ^ (-s - 1 / 2) * (x : ℂ) ^ (-(1 / 2 : ℂ)) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]; ring
      _ = (x : ℂ) ^ ((-s - 1 / 2) + -(1 / 2 : ℂ) + 1) := by rw [Complex.cpow_add _ _ hx', Complex.cpow_add _ _ hx']
      _ = (x : ℂ) ^ (-s) := by congr 1; ring
  linear_combination ((I : ℂ) + (A : ℂ)) * h1

theorem LSeriesSummable_gC {M : ℝ} (hc : ∀ n, |c n| ≤ M) {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (gC c) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨M, fun n hn => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [gC, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hΛ : (Λ n : ℝ) ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (by linarith))
  calc (Λ n : ℝ) * |c n| ≤ n * M :=
        mul_le_mul hΛ (hc n) (abs_nonneg _) (by linarith)
    _ = M * n := mul_comm _ _

/-- `∫₁^∞ t^{−(s−1)} eC(t) dt = L(Λc, s)/s − a/(s − 1)` for `Re s > 2`. -/
theorem integral_eC {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a : ℝ) {s : ℂ} (hs : 2 < s.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s - 1)) * ((eC c a t : ℝ) : ℂ) = LSeries (gC c) s / s - a / (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  have hpt : ∀ t : ℝ, 1 < t → (t : ℂ) ^ (-(s - 1)) * ((eC c a t : ℝ) : ℂ)
      = psum (gC c) t * (t : ℂ) ^ (-(s + 1)) - (a : ℂ) * (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    have e1 : (t : ℂ) ^ (-(s - 1)) = (t : ℂ) ^ (-s) * t := by
      rw [show -(s - 1) = -s + 1 by ring, Complex.cpow_add _ _ ht', Complex.cpow_one]
    have e2 : (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) * (t : ℂ)⁻¹ := by
      rw [show -(s + 1) = -s + (-1) by ring, Complex.cpow_add _ _ ht', Complex.cpow_neg_one]
    rw [e1, e2, psum_gC]
    simp only [eC, if_pos ht.le]
    push_cast
    field_simp
  have hA : IntegrableOn (fun t : ℝ => psum (gC c) t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    refine integrableOn_of_bound' (((measurable_psum _).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable) (a := 1 - s.re) (K := M) (by linarith) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [norm_mul, norm_cpow_of_pos ht0, psum_gC, Complex.norm_real, Real.norm_eq_abs]
    have hc' := abs_chebC_le_sq hc ht.le
    have hp : 0 < t ^ (-(s + 1)).re := Real.rpow_pos_of_pos ht0 _
    calc |chebC c t| * t ^ (-(s + 1)).re ≤ M * t ^ 2 * t ^ (-(s + 1)).re := mul_le_mul_of_nonneg_right hc' hp.le
      _ = M * t ^ (1 - s.re) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 2; simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub hA ((integrableOn_cpow_neg h1).const_mul _),
    integral_const_mul, integral_Ioi_cpow_neg h1]
  have hO : psum (gC c) =O[atTop] fun x : ℝ => x ^ (2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [psum_gC, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_two]
    exact abs_chebC_le_sq hc hx
  have hL := LSeries_eq_mellinCont (gC c) (by norm_num : (0 : ℝ) ≤ 2) hO (by linarith : (2 : ℝ) < s.re)
    (LSeriesSummable_gC hc hs)
  rw [hL]
  unfold mellinCont
  field_simp

/-- The tail primitive step for a bounded integrand. -/
theorem tail_primitive_bdd (e : ℝ → ℝ) (he : Measurable e) {B : ℝ} (hB : 0 < B)
    (hbd : ∀ t : ℝ, 1 ≤ t → |e t| ≤ B) (w : ℂ) (hw : 1 < w.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(w + 1)) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ)
      = w⁻¹ * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ) := by
  have h := tail_primitive_vendored (fun t => B⁻¹ * e t) (measurable_const.mul he) 0 le_rfl
    (fun t ht => by
      rw [Real.rpow_zero, abs_mul, abs_inv, abs_of_pos hB]
      exact inv_mul_le_one_of_le₀ (hbd t ht) hB.le) w (by linarith)
  simp only [intervalIntegral.integral_const_mul, Complex.ofReal_mul] at h
  have hL : ∀ x : ℝ, (x : ℂ) ^ (-(w + 1)) * (((B⁻¹ : ℝ) : ℂ) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ))
      = ((B⁻¹ : ℝ) : ℂ) * ((x : ℂ) ^ (-(w + 1)) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ)) := fun x => by ring
  have hR : ∀ t : ℝ, (t : ℂ) ^ (-w) * (((B⁻¹ : ℝ) : ℂ) * ((e t : ℝ) : ℂ))
      = ((B⁻¹ : ℝ) : ℂ) * ((t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ)) := fun t => by ring
  simp_rw [hL, hR, integral_const_mul] at h
  have hB' : ((B⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact inv_ne_zero hB.ne'
  have h' := h
  rw [mul_left_comm] at h'
  exact mul_left_cancel₀ hB' h'

/-- The transform of the reader: `(L(Λc, s)/s − a/(s−1))/(s−1) + A/(s−1)` for `Re s > 2`. -/
theorem tailMellin_rC {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ) {s : ℂ} (hs : 2 < s.re) :
    tailMellin (rC c a A) s = (s - 1)⁻¹ * (LSeries (gC c) s / s - a / (s - 1)) + (A : ℂ) / (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hP : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) * (((∫ t in (1 : ℝ)..x, eC c a t) : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
      (intervalIntegral.continuous_primitive (intervalIntegrable_eC hc a) 1).measurable)).aestronglyMeasurable)
      (a := 1 - s.re) (K := M + |a|) (by linarith) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := by linarith
    rw [norm_mul, norm_cpow_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
    have hI := abs_integral_eC_le hc a hx.le
    have hp : 0 < x ^ (-s).re := Real.rpow_pos_of_pos hx0 _
    have hB : 0 ≤ M + |a| := by positivity
    calc x ^ (-s).re * |∫ t in (1 : ℝ)..x, eC c a t| ≤ x ^ (-s).re * ((M + |a|) * x) :=
          mul_le_mul_of_nonneg_left (hI.trans (by nlinarith)) hp.le
      _ = (M + |a|) * (x ^ (-s).re * x) := by ring
      _ = (M + |a|) * x ^ (1 - s.re) := by
          congr 1
          rw [mul_comm, ← Real.rpow_one_add' hx0.le (by simp only [Complex.neg_re]; linarith)]
          simp only [Complex.neg_re]; ring_nf
  have hC : IntegrableOn (fun x : ℝ => (A : ℂ) * (x : ℂ) ^ (-s)) (Ioi 1) :=
    (integrableOn_cpow_neg h1).const_mul _
  unfold tailMellin
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => cpow_GintC a A (lt_trans one_pos hx)),
    integral_add hP hC, integral_const_mul, integral_Ioi_cpow_neg h1]
  have htp := tail_primitive_bdd (eC c a) (measurable_eC c a) (B := M + |a| + 1) (by positivity)
    (fun t _ => by linarith [abs_eC_le hc a t]) (s - 1) (by simp; linarith)
  rw [show -(s - 1 + 1) = -s by ring] at htp
  rw [htp, integral_eC hc a hs]
  ring

theorem abs_rC_le {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |rC c a A x| ≤ (M + |a| + |A|) * x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  unfold rC
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  calc |GintC c a A x| * x ^ (-(1 / 2 : ℝ)) ≤ (M + |a| + |A|) * x ^ 2 * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_GintC_le hc a A hx) (Real.rpow_pos_of_pos hx0 _).le
    _ = (M + |a| + |A|) * x ^ (3 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num

end Coeff

/-! ## The door for an entire `Z` -/

section Door

variable {c : ℕ → ℝ}

/-- `F(s) = −Z′(s) + (A s − a) Z(s)`. -/
def FZ (Z : ℂ → ℂ) (a A : ℝ) (s : ℂ) : ℂ := -deriv Z s + ((A : ℂ) * s - a) * Z s

/-- `F(s)/(s − 1)`, extended across `s = 1`. -/
def RZ (Z : ℂ → ℂ) (a A : ℝ) : ℂ → ℂ := dslope (FZ Z a A) 1

theorem differentiable_RZ {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z) (a A : ℝ) : Differentiable ℂ (RZ Z a A) := by
  have hdz : Differentiable ℂ (deriv Z) := (hZ.contDiff (n := 2)).differentiable_deriv_two
  have hF : Differentiable ℂ (FZ Z a A) :=
    hdz.neg.add ((((differentiable_const _).mul differentiable_id).sub (differentiable_const _)).mul hZ)
  exact differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn)

/-- **The relation**: `s · Z(s) · (transform of the reader) = R(s)` for `Re s > 2`, given the logarithmic derivative of
`Z` on `Re s > 2` and the cancellation `F(1) = 0`. -/
theorem rel_rC {M : ℝ} (hc : ∀ n, |c n| ≤ M) (Z : ℂ → ℂ) (a A : ℝ)
    (hL : ∀ s : ℂ, 2 < s.re → Z s ≠ 0 ∧ LSeries (gC c) s = -deriv Z s / Z s + a / (s - 1))
    (h1 : FZ Z a A 1 = 0) {s : ℂ} (hs : 2 < s.re) :
    s * Z s * tailMellin (rC c a A) s = RZ Z a A s := by
  have h1' : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1'; norm_num at h1'
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1'; norm_num at h1'
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  obtain ⟨hZ0, hLs⟩ := hL s hs
  rw [tailMellin_rC hc a A hs, hLs]
  unfold RZ
  rw [dslope_of_ne _ hs1, slope_def_field, h1, sub_zero]
  unfold FZ
  field_simp
  ring

/-- **Door for an entire `Z` and a real bounded coefficient sequence.** Let `|c n| ≤ M`, let `Z` be entire with no real
zero right of `1/2`, with `L(Λc, s) = −Z′/Z(s) + a/(s − 1)` on `Re s > 2` and `−Z′(1) + (A − a) Z(1) = 0`. If for one sign
`σ` and every `ε > 0`, `σ · (Σ_{n≤x} Λ(n)c(n)(x/n − 1) − a x log x + A x) ≤ C x^{1/2+ε}` for all large `x`, then `Z` has
no zero on `Re s > 1/2`. On the proof path it is the common step of every Riesz-type one-sided door, through Landau's step
(`landau_core_Z`). -/
theorem ne_zero_of_coeff_bound (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) (hZreal : ∀ t : ℝ, 1 / 2 < t → Z (t : ℂ) ≠ 0)
    {M : ℝ} (hc : ∀ n, |c n| ≤ M) (a A : ℝ)
    (hL : ∀ s : ℂ, 2 < s.re → Z s ≠ 0 ∧ LSeries (gC c) s = -deriv Z s / Z s + a / (s - 1))
    (h1 : -deriv Z 1 + ((A : ℂ) - a) * Z 1 = 0)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * (SC c x - a * x * Real.log x + A * x) ≤ C * x ^ (1 / 2 + ε))
    (s : ℂ) (hs : 1 / 2 < s.re) : Z s ≠ 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hF1 : FZ Z a A 1 = 0 := by unfold FZ; rw [mul_one]; exact h1
  set ε : ℝ := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, X0, hC⟩ := hbound ε hε
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  set B : ℝ := M + |a| + |A| with hBdef
  have hB0 : 0 ≤ B := by positivity
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := B * X1 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hone : ∀ x : ℝ, 1 < x → σ * rC c a A x ≤ max C K * x ^ ε := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
    rcases le_or_gt X0 x with hX | hX
    · have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * rC c a A x = (σ * (SC c x - a * x * Real.log x + A * x)) * x ^ (-(1 / 2 : ℝ)) := by
            rw [SC_eq_GintC hc a A hx.le]; unfold rC; ring
        _ ≤ (C * x ^ (1 / 2 + ε)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hC x hX) hp.le
        _ = C * x ^ ε := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * rC c a A x ≤ |σ * rC c a A x| := le_abs_self _
        _ = |rC c a A x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ B * x ^ (3 / 2 : ℝ) := abs_rC_le hc a A hx.le
        _ ≤ K := by rw [hK]; gcongr
        _ ≤ K * x ^ ε := le_mul_of_one_le_right hK0 hxε
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hcont : ContinuousOn (rC c a A) (Ioi 1) := (continuous_GintC hc a A).continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn (rC c a A) (Ioi 1) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hinit : IntegrableOn (tailFun (rC c a A) ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (a := -2) (K := B) ?_ (by norm_num) ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        ((continuous_GintC hc a A).measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith
      simp only [tailFun]
      rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      have hr := abs_rC_le hc a A ht.le
      have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
      calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |rC c a A t|
          ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (B * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hr hp.le
        _ = B * t ^ (-2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
  obtain ⟨T, hTd, hTrel⟩ := landau_core_Z Z hZ hZreal (rC c a A) (fun z => z) (RZ Z a A) differentiable_id
    (differentiable_RZ hZ a A) (fun t ht => Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < t).ne') hloc 3 hinit
    (fun z hz => rel_rC hc Z a A hL hF1 (by linarith)) σ ε (max C K) hε hone
  set b : ℂ := ((1 / 2 + ε : ℝ) : ℂ) with hb
  have hUo : IsOpen {z : ℂ | 1 / 2 + ε < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ {z : ℂ | 1 / 2 + ε < z.re} := by show 1 / 2 + ε < s.re; rw [hεdef]; linarith
  have hbne : ∀ z : ℂ, 1 / 2 + ε < z.re → z - b ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    rw [hb] at this
    simp at this
    linarith
  set Cc : ℂ := ((max C K : ℝ) : ℂ) with hCc
  set q : ℂ → ℂ := fun z =>
    ((σ : ℂ) * (z - b) * ((A : ℂ) * z - a) - (z - 1) * (Cc * z - (z - b) * z * T z)) / ((σ : ℂ) * (z - b)) with hq
  have hTc : ContinuousAt T s := (hTd.differentiableAt (hUo.mem_nhds hsU)).continuousAt
  have hden : (σ : ℂ) * (s - b) ≠ 0 := mul_ne_zero hσ0 (hbne s hsU)
  have hqc : ContinuousAt q s := by
    refine ContinuousAt.div ?_ (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) hden
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)).sub
      ((continuousAt_id.sub continuousAt_const).mul ((continuousAt_const.mul continuousAt_id).sub
        (((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul hTc)))
  have hode : ∀ᶠ z in 𝓝 s, deriv Z z = q z * Z z := by
    filter_upwards [hUo.mem_nhds hsU] with z hz
    have he := hTrel z hz
    have hzb : z - b ≠ 0 := hbne z hz
    have hdz : (σ : ℂ) * (z - b) ≠ 0 := mul_ne_zero hσ0 hzb
    have hsm : (z - 1) * RZ Z a A z = FZ Z a A z := by
      have := sub_smul_dslope (FZ Z a A) 1 z
      rw [smul_eq_mul, hF1, sub_zero] at this
      exact this
    unfold FZ at hsm
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hdz]
    linear_combination ((σ : ℂ) * (z - b)) * hsm - (z - 1) * he
  intro hzero
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (hZ.analyticAt s) hqc hode hzero
  have hall : Set.EqOn Z 0 (Set.univ : Set ℂ) :=
    (hZ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hloc0
  exact hZreal 2 (by norm_num) (by simpa using hall (Set.mem_univ ((2 : ℝ) : ℂ)))

end Door

/-! ## Conjugate characters -/

section Conj

open DirichletCharacter

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem LSeries_inv_eq_conj (ψ : DirichletCharacter ℂ n) (s : ℂ) :
    LSeries (fun k => ψ⁻¹ k) s = conj (LSeries (fun k => ψ k) (conj s)) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  congr 1
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [LSeries.term_of_ne_zero hk, LSeries.term_of_ne_zero hk, map_div₀, ← MulChar.star_apply' ψ,
      Complex.star_def]
    congr 1
    have harg : (k : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
    rw [Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]

/-- `L(ψ⁻¹, s) = conj L(ψ, conj s)` for a nontrivial Dirichlet character `ψ`. On the proof path it turns `L(χ) L(χ⁻¹)`
into `|L(χ)|²` on the real axis and the pair of logarithmic derivatives at `1` into `2 Re`. -/
theorem LFunction_inv_eq_conj (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1) (s : ℂ) :
    LFunction ψ⁻¹ s = conj (LFunction ψ (conj s)) := by
  have hf : Differentiable ℂ (fun z => conj (LFunction ψ (conj z))) := fun x => by
    have := (differentiable_LFunction hψ (conj x)).conj_conj
    rw [Complex.conj_conj] at this
    exact this
  have hg : Differentiable ℂ (LFunction ψ⁻¹) := differentiable_LFunction (inv_ne_one.2 hψ)
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : LFunction ψ⁻¹ =ᶠ[𝓝 (2 : ℂ)] fun z => conj (LFunction ψ (conj z)) := by
    filter_upwards [hU] with z hz
    have hz' : 1 < (conj z).re := by simpa using hz
    rw [LFunction_eq_LSeries _ hz, LFunction_eq_LSeries _ hz', LSeries_inv_eq_conj]
  have h := (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2) hev
  exact h (Set.mem_univ s)

theorem deriv_LFunction_inv (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1) (s : ℂ) :
    deriv (LFunction ψ⁻¹) s = conj (deriv (LFunction ψ) (conj s)) := by
  have : LFunction ψ⁻¹ = (conj ∘ LFunction ψ ∘ conj) := funext (LFunction_inv_eq_conj ψ hψ)
  rw [this, deriv_conj_conj]
  rfl

theorem logDeriv_LFunction_inv_one (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1) :
    logDeriv (LFunction ψ⁻¹) 1 = conj (logDeriv (LFunction ψ) 1) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_LFunction_inv ψ hψ, LFunction_inv_eq_conj ψ hψ, map_one, map_div₀]

theorem LFunction_inv_real_ne_zero (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1) {t : ℝ}
    (ht : LFunction ψ (t : ℂ) ≠ 0) : LFunction ψ⁻¹ (t : ℂ) ≠ 0 := by
  rw [LFunction_inv_eq_conj ψ hψ, Complex.conj_ofReal]
  exact (map_ne_zero _).2 ht

theorem LSeries_twist_eq_neg_logDeriv (ψ : DirichletCharacter ℂ n) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k => ψ k * (Λ k : ℂ)) s = -logDeriv (LFunction ψ) s := by
  have h := LSeries_twist_vonMangoldt_eq ψ hs
  rw [logDeriv_apply, LFunction_eq_LSeries ψ hs, deriv_LFunction_eq_deriv_LSeries ψ hs]
  exact h.trans (neg_div _ _)

end Conj

theorem LSeries_vonM_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries vonM s = -logDeriv zetaReg s + 1 / (s - 1) := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
  have hz : zetaReg s ≠ 0 := zetaReg_ne_zero_of_one_le_re hs.le
  rw [logDeriv_apply, deriv_zetaReg hs, zetaSing_of_ne hs1, LSeries_one_eq_riemannZeta hs]
  field_simp
  ring

/-! ## The family -/

section Family

open DirichletCharacter

variable {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]

/-- `Σ_{n≤x} Λ(n) ψ(n) (x/n − 1)`. -/
def Schi {n : ℕ} (ψ : DirichletCharacter ℂ n) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * ψ k * ((x / k - 1 : ℝ) : ℂ)

/-- `Σ_{n≤x} Λ(n) ψ(n) (x/n − 1) + x · L′(1, ψ)/L(1, ψ)`. -/
def gChi {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) (x : ℝ) : ℂ :=
  Schi ψ x + x * (deriv (LFunction ψ) 1 / LFunction ψ 1)

/-- The weighted family sum `a₀ · Gz(x) + Σᵢ aᵢ · 2 Re gChi(χᵢ, x)`. On the proof path it is the quantity whose
one-sided growth the family door turns into zero-freeness of `ζ` and every `L(χᵢ)`. -/
def Gm (χ : (i : ι) → DirichletCharacter ℂ (N i)) (a0 : ℕ) (a : ι → ℕ) (x : ℝ) : ℝ :=
  a0 * Gz x + ∑ i, a i * (2 * (gChi (χ i) x).re)

/-- The coefficient `a₀ + Σᵢ aᵢ · 2 Re χᵢ(n)`. -/
def cfam (χ : (i : ι) → DirichletCharacter ℂ (N i)) (a0 : ℕ) (a : ι → ℕ) (k : ℕ) : ℝ :=
  a0 + ∑ i, a i * (2 * (χ i k).re)

/-- The linear coefficient `a₀(1 + γ) + Σᵢ aᵢ · 2 Re L′(1, χᵢ)/L(1, χᵢ)`. -/
def Afam (χ : (i : ι) → DirichletCharacter ℂ (N i)) (a0 : ℕ) (a : ι → ℕ) : ℝ :=
  a0 * (1 + Real.eulerMascheroniConstant) + ∑ i, a i * (2 * (deriv (LFunction (χ i)) 1 / LFunction (χ i) 1).re)

/-- `zetaReg^{a₀} · Πᵢ (L(χᵢ) L(χᵢ⁻¹))^{aᵢ}`. -/
def Zfam (χ : (i : ι) → DirichletCharacter ℂ (N i)) (a0 : ℕ) (a : ι → ℕ) (s : ℂ) : ℂ :=
  zetaReg s ^ a0 * ∏ i, (LFunction (χ i) s * LFunction (χ i)⁻¹ s) ^ a i

variable (χ : (i : ι) → DirichletCharacter ℂ (N i)) (a0 : ℕ) (a : ι → ℕ)

theorem re_gChi {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) (x : ℝ) :
    (gChi ψ x).re = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℝ) * (ψ k).re * (x / k - 1)
      + x * (deriv (LFunction ψ) 1 / LFunction ψ 1).re := by
  simp [gChi, Schi, Complex.re_sum, Complex.mul_re]

omit [∀ i, NeZero (N i)] in
theorem SC_cfam (x : ℝ) : SC (cfam χ a0 a) x
    = a0 * Sz x + ∑ i, a i * (2 * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℝ) * (χ i k).re * (x / k - 1)) := by
  unfold SC cfam Sz
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem Gm_eq (x : ℝ) :
    Gm χ a0 a x = SC (cfam χ a0 a) x - a0 * x * Real.log x + Afam χ a0 a * x := by
  rw [SC_cfam]
  unfold Gm Afam Gz
  simp only [re_gChi]
  simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  have : ∀ i, (a i : ℝ) * (2 * (x * (deriv (LFunction (χ i)) 1 / LFunction (χ i) 1).re))
      = (a i : ℝ) * (2 * (deriv (LFunction (χ i)) 1 / LFunction (χ i) 1).re) * x := fun i => by ring
  simp only [this]
  ring

omit [∀ i, NeZero (N i)] in
theorem abs_cfam_le (k : ℕ) : |cfam χ a0 a k| ≤ a0 + ∑ i, (a i : ℝ) * 2 := by
  unfold cfam
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_two]
  have h := (Complex.abs_re_le_norm (χ i k)).trans (DirichletCharacter.norm_le_one (χ i) k)
  have : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
  nlinarith

omit [∀ i, NeZero (N i)] in
theorem gC_cfam : gC (cfam χ a0 a) = (a0 : ℂ) • vonM
    + ∑ i, (a i : ℂ) • ((fun k : ℕ => χ i k * (Λ k : ℂ)) + (fun k : ℕ => (χ i)⁻¹ k * (Λ k : ℂ))) := by
  funext k
  simp only [gC, cfam, vonM, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  push_cast
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (2 : ℂ) * ((χ i k).re : ℂ) = χ i k + (χ i)⁻¹ k := by
      rw [← MulChar.star_apply' (χ i), Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [show (Λ k : ℂ) * ((a i : ℂ) * (2 * ((χ i k).re : ℂ))) = (a i : ℂ) * ((2 * ((χ i k).re : ℂ)) * Λ k) by ring,
      h2]
    ring

theorem LSeries_gC_cfam {s : ℂ} (hs : 1 < s.re) : LSeries (gC (cfam χ a0 a)) s
    = a0 * LSeries vonM s + ∑ i, a i * (-logDeriv (LFunction (χ i)) s - logDeriv (LFunction (χ i)⁻¹) s) := by
  have hT : ∀ i, LSeriesSummable (fun k : ℕ => χ i k * (Λ k : ℂ)) s := fun i =>
    LSeriesSummable_twist_vonMangoldt (χ i) hs
  have hT' : ∀ i, LSeriesSummable (fun k : ℕ => (χ i)⁻¹ k * (Λ k : ℂ)) s := fun i =>
    LSeriesSummable_twist_vonMangoldt (χ i)⁻¹ hs
  have hP : ∀ i ∈ (Finset.univ : Finset ι), LSeriesSummable
      ((a i : ℂ) • ((fun k : ℕ => χ i k * (Λ k : ℂ)) + (fun k : ℕ => (χ i)⁻¹ k * (Λ k : ℂ)))) s :=
    fun i _ => ((hT i).add (hT' i)).smul _
  rw [gC_cfam, LSeries_add ((LSeriesSummable_vonM hs).smul _) (LSeriesSummable.sum hP), LSeries_smul,
    LSeries_sum hP]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LSeries_smul, LSeries_add (hT i) (hT' i), LSeries_twist_eq_neg_logDeriv _ hs,
    LSeries_twist_eq_neg_logDeriv _ hs]
  ring

variable {χ}

theorem Zfam_ne_zero {s : ℂ} (hz : zetaReg s ≠ 0) (hL : ∀ i, LFunction (χ i) s ≠ 0)
    (hL' : ∀ i, LFunction (χ i)⁻¹ s ≠ 0) : Zfam χ a0 a s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hz) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero (hL i) (hL' i)))

theorem differentiable_Zfam (hχ : ∀ i, χ i ≠ 1) : Differentiable ℂ (Zfam χ a0 a) := by
  unfold Zfam
  refine (differentiable_zetaReg.pow _).mul ?_
  refine Differentiable.fun_finsetProd fun i _ => ?_
  exact ((differentiable_LFunction (hχ i)).mul (differentiable_LFunction (inv_ne_one.2 (hχ i)))).pow _

theorem logDeriv_Zfam (hχ : ∀ i, χ i ≠ 1) {s : ℂ} (hz : zetaReg s ≠ 0) (hL : ∀ i, LFunction (χ i) s ≠ 0)
    (hL' : ∀ i, LFunction (χ i)⁻¹ s ≠ 0) :
    logDeriv (Zfam χ a0 a) s = a0 * logDeriv zetaReg s
      + ∑ i, a i * (logDeriv (LFunction (χ i)) s + logDeriv (LFunction (χ i)⁻¹) s) := by
  have hd : ∀ i, DifferentiableAt ℂ (LFunction (χ i)) s := fun i => differentiable_LFunction (hχ i) s
  have hd' : ∀ i, DifferentiableAt ℂ (LFunction (χ i)⁻¹) s := fun i =>
    differentiable_LFunction (inv_ne_one.2 (hχ i)) s
  have hprod : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℂ
      (fun z => (LFunction (χ i) z * LFunction (χ i)⁻¹ z) ^ a i) s := fun i _ => ((hd i).mul (hd' i)).pow _
  have hprod0 : ∀ i ∈ (Finset.univ : Finset ι), (LFunction (χ i) s * LFunction (χ i)⁻¹ s) ^ a i ≠ 0 :=
    fun i _ => pow_ne_zero _ (mul_ne_zero (hL i) (hL' i))
  unfold Zfam
  rw [logDeriv_mul (f := fun z => zetaReg z ^ a0) (g := fun z => ∏ i, (LFunction (χ i) z * LFunction (χ i)⁻¹ z) ^ a i)
    s (pow_ne_zero _ hz) (Finset.prod_ne_zero_iff.2 hprod0) ((differentiable_zetaReg s).pow _)
    (DifferentiableAt.fun_finsetProd hprod)]
  rw [logDeriv_fun_pow (differentiable_zetaReg s), logDeriv_prod hprod0 hprod]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := logDeriv_fun_pow (f := fun z => LFunction (χ i) z * LFunction (χ i)⁻¹ z) ((hd i).mul (hd' i)) (a i)
  rw [hp, logDeriv_mul s (hL i) (hL' i) (hd i) (hd' i)]

theorem Zfam_rel (hχ : ∀ i, χ i ≠ 1) {s : ℂ} (hs : 2 < s.re) :
    Zfam χ a0 a s ≠ 0 ∧
      LSeries (gC (cfam χ a0 a)) s = -deriv (Zfam χ a0 a) s / Zfam χ a0 a s + (a0 : ℝ) / (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have hz : zetaReg s ≠ 0 := zetaReg_ne_zero_of_one_le_re h1.le
  have hL : ∀ i, LFunction (χ i) s ≠ 0 := fun i => LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) h1.le
  have hL' : ∀ i, LFunction (χ i)⁻¹ s ≠ 0 := fun i =>
    LFunction_ne_zero_of_one_le_re _ (Or.inl (inv_ne_one.2 (hχ i))) h1.le
  refine ⟨Zfam_ne_zero a0 a hz hL hL', ?_⟩
  rw [neg_div, ← logDeriv_apply, logDeriv_Zfam a0 a hχ hz hL hL', LSeries_gC_cfam χ a0 a h1,
    LSeries_vonM_eq_neg_logDeriv h1]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, neg_add, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

theorem Zfam_one (hχ : ∀ i, χ i ≠ 1) :
    -deriv (Zfam χ a0 a) 1 + ((Afam χ a0 a : ℂ) - (a0 : ℝ)) * Zfam χ a0 a 1 = 0 := by
  have hz : zetaReg 1 ≠ 0 := by simp [zetaReg]
  have hL : ∀ i, LFunction (χ i) 1 ≠ 0 := fun i => LFunction_apply_one_ne_zero (hχ i)
  have hL' : ∀ i, LFunction (χ i)⁻¹ 1 ≠ 0 := fun i => LFunction_apply_one_ne_zero (inv_ne_one.2 (hχ i))
  have hZ1 := Zfam_ne_zero a0 a hz hL hL'
  have hd : deriv (Zfam χ a0 a) 1 = logDeriv (Zfam χ a0 a) 1 * Zfam χ a0 a 1 := by
    rw [logDeriv_apply, div_mul_cancel₀ _ hZ1]
  have hζ : logDeriv zetaReg 1 = (Real.eulerMascheroniConstant : ℂ) := by
    rw [logDeriv_apply, deriv_zetaReg_one, show zetaReg 1 = 1 by simp [zetaReg], div_one]
  rw [hd, logDeriv_Zfam a0 a hχ hz hL hL', hζ]
  simp only [fun i => logDeriv_LFunction_inv_one (χ i) (hχ i), Complex.add_conj]
  unfold Afam
  simp only [logDeriv_apply]
  push_cast
  ring

theorem Zfam_real_ne_zero (hχ : ∀ i, χ i ≠ 1)
    (hreal : ∀ i, ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction (χ i) (t : ℂ) ≠ 0)
    (t : ℝ) (ht : 1 / 2 < t) : Zfam χ a0 a (t : ℂ) ≠ 0 := by
  have hL : ∀ i, LFunction (χ i) (t : ℂ) ≠ 0 := by
    intro i
    rcases lt_or_ge t 1 with h | h
    · exact hreal i t ht h
    · exact LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) (by simpa using h)
  exact Zfam_ne_zero a0 a (zetaReg_ne_zero_of_real ht) hL fun i => LFunction_inv_real_ne_zero _ (hχ i) (hL i)

/-! ## The family door -/

/-- **`Z` of the family is zero-free right of `1/2`, given no real zero.** If `Zfam` has no real zero right of `1/2`
and for one sign `σ` and every `ε > 0`, `σ · Gm(x) ≤ C x^{1/2+ε}` for all large `x`, then
`zetaReg^{a₀} · Πᵢ (L(χᵢ) L(χᵢ⁻¹))^{aᵢ}` has no zero on `Re s > 1/2`. On the proof path it is the family door with the
real-axis input kept as one hypothesis on `Zfam`. -/
theorem Zfam_ne_zero_of_Gm_bound_of_real (hχ : ∀ i, χ i ≠ 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * Gm χ a0 a x ≤ C * x ^ (1 / 2 + ε))
    (hZreal : ∀ t : ℝ, 1 / 2 < t → Zfam χ a0 a (t : ℂ) ≠ 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : Zfam χ a0 a s ≠ 0 :=
  ne_zero_of_coeff_bound (Zfam χ a0 a) (differentiable_Zfam a0 a hχ) hZreal (abs_cfam_le χ a0 a) (a0 : ℝ)
    (Afam χ a0 a) (fun _ hs => Zfam_rel a0 a hχ hs) (Zfam_one a0 a hχ) σ hσ
    (fun ε hε => by
      obtain ⟨C, X0, h⟩ := hbound ε hε
      exact ⟨C, X0, fun x hx => by rw [← Gm_eq]; exact h x hx⟩) s hs

/-- **Door: a one-sided bound on the family sum `Gm` gives RH and zero-free `L(χᵢ)`.** Let `χᵢ` be nontrivial Dirichlet
characters, `a₀ ≥ 1` and `aᵢ` natural weights, and `Gm(x) = a₀ Gz(x) + Σᵢ aᵢ · 2 Re gChi(χᵢ, x)`. If for one sign `σ` and
every `ε > 0`, `σ · Gm(x) ≤ C x^{1/2+ε}` for all large `x`, and no `L(χᵢ)` vanishes on the real segment `(1/2, 1)`, then
RH holds and every `L(χᵢ)` with `aᵢ ≠ 0` has no zero on `Re s > 1/2`. On the proof path it is the one-sided input of the
alpo.ge tree's character-family engine read as a door of ours, through Landau's step (`landau_core_Z`). -/
theorem riemannHypothesis_of_Gm_bound (hχ : ∀ i, χ i ≠ 1) (ha0 : 1 ≤ a0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * Gm χ a0 a x ≤ C * x ^ (1 / 2 + ε))
    (hreal : ∀ i, ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction (χ i) (t : ℂ) ≠ 0) :
    RiemannHypothesis ∧ ∀ i, a i ≠ 0 → ∀ s : ℂ, 1 / 2 < s.re → LFunction (χ i) s ≠ 0 := by
  have hZ := Zfam_ne_zero_of_Gm_bound_of_real a0 a hχ σ hσ hbound (Zfam_real_ne_zero a0 a hχ hreal)
  refine ⟨RH.riemann_hypothesis_of_zeta_ne_zero fun s hs => ?_, fun i hi s hs => ?_⟩
  · rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1
    have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
    intro hzero
    apply hZ s hs
    unfold Zfam
    rw [zetaReg_of_ne hs1, hzero, mul_zero, zero_pow (by omega), zero_mul]
  · intro h0
    apply hZ s hs
    unfold Zfam
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_mul, zero_pow hi]), mul_zero]

/-- **The family door with the eventual bound `Gm(y) ≤ y^θ`.** If for every `θ > 1/2`, `Gm(y) ≤ y^θ` for all large `y`
(and no `L(χᵢ)` vanishes on `(1/2, 1)`), then RH holds and every `L(χᵢ)` with `aᵢ ≠ 0` has no zero on `Re s > 1/2`. On
the proof path it is the alpo.ge tree's `ChebyshevGrowthImpliesZeroFree` hypothesis read as our door. -/
theorem riemannHypothesis_of_Gm_le_rpow (hχ : ∀ i, χ i ≠ 1) (ha0 : 1 ≤ a0)
    (hθ : ∀ θ : ℝ, 1 / 2 < θ → ∃ X0 : ℝ, ∀ y : ℝ, X0 ≤ y → Gm χ a0 a y ≤ y ^ θ)
    (hreal : ∀ i, ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction (χ i) (t : ℂ) ≠ 0) :
    RiemannHypothesis ∧ ∀ i, a i ≠ 0 → ∀ s : ℂ, 1 / 2 < s.re → LFunction (χ i) s ≠ 0 :=
  riemannHypothesis_of_Gm_bound a0 a hχ ha0 1 (Or.inl rfl)
    (fun ε hε => by
      obtain ⟨X0, h⟩ := hθ (1 / 2 + ε) (by linarith)
      exact ⟨1, X0, fun x hx => by rw [one_mul, one_mul]; exact h x hx⟩) hreal

end Family

/-- **The one-character door.** For a nontrivial Dirichlet character `ψ`, weights `a₀ ≥ 1` and `a₁`, if for one sign
`σ` and every `ε > 0`, `σ · (a₀ Gz(x) + a₁ · 2 Re gChi(ψ, x)) ≤ C x^{1/2+ε}` for all large `x`, and `L(ψ)` has no zero on
`(1/2, 1)`, then RH holds and, when `a₁ ≠ 0`, `L(ψ)` has no zero on `Re s > 1/2`. On the proof path it is the family door
for one character. -/
theorem riemannHypothesis_of_one_char_bound {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) (hψ : ψ ≠ 1)
    (a0 a1 : ℕ) (ha0 : 1 ≤ a0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * (a0 * Gz x + a1 * (2 * (gChi ψ x).re)) ≤ C * x ^ (1 / 2 + ε))
    (hreal : ∀ t : ℝ, 1 / 2 < t → t < 1 → DirichletCharacter.LFunction ψ (t : ℂ) ≠ 0) :
    RiemannHypothesis ∧ (a1 ≠ 0 → ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction ψ s ≠ 0) := by
  have hGm : ∀ x, Gm (N := fun _ : Unit => n) (fun _ => ψ) a0 (fun _ => a1) x
      = a0 * Gz x + a1 * (2 * (gChi ψ x).re) := fun x => by simp [Gm]
  obtain ⟨hRH, hL⟩ := riemannHypothesis_of_Gm_bound (N := fun _ : Unit => n) (χ := fun _ => ψ) a0 (fun _ => a1)
    (fun _ => hψ) ha0 σ hσ (fun ε hε => by simpa only [hGm] using hbound ε hε) (fun _ => hreal)
  exact ⟨hRH, fun h1 => hL () h1⟩

/-! ## Every character from the one-character bounds -/

section EveryCharacter

open DirichletCharacter

/-- A nontrivial Dirichlet character modulo 3 exists. -/
theorem exists_ne_one_mod_three : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 := by
  have h2 : IsUnit (2 : ZMod 3) := IsUnit.of_mul_eq_one (2 : ZMod 3) (by decide)
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 3)
    (a := (2 : ZMod 3)) (by decide)
  exact ⟨χ, fun h => hχ (by rw [h, MulChar.one_apply h2])⟩

/-- An Euler factor `1 − p^{−s}` is nonzero for `Re s > 0`. -/
theorem one_sub_prime_cpow_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← (sub_eq_zero.mp h)]; simp
  rw [Complex.norm_natCast_cpow_of_pos hp.pos] at h1
  have : (p : ℝ) ^ (-s).re < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp; linarith)
  linarith

/-- Under Mathlib's `RiemannHypothesis`, `ζ(s) ≠ 0` for `Re s > 1/2`, `s ≠ 1`. -/
theorem riemannZeta_ne_zero_of_rh (h : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have := h s hz (by
    rintro ⟨n, rfl⟩
    simp at hs
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith) hs1
  linarith

/-- **`EveryCharacter` from the one-sided bounds.** If for every modulus `N` and every nontrivial
`χ : DirichletCharacter ℂ N`, `Gz(x) + 2 Re gChi(χ, x) ≤ C x^{1/2+ε}` for all large `x` and every `ε > 0`, and `L(χ)` has
no zero on `(1/2, 1)`, then every Dirichlet `L`-function is zero-free on `Re s > 1/2` except the pole of a trivial
character at `s = 1`. On the proof path it supplies the input of the sealed `AlpoClose` doors from the family door. -/
theorem everyCharacter_of_char_bounds
    (hbound : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gz x + 2 * (gChi χ x).re ≤ C * x ^ (1 / 2 + ε))
    (hreal : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction χ (t : ℂ) ≠ 0) :
    RH.AlpoClose.EveryCharacter := by
  have door : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      RiemannHypothesis ∧ ∀ s : ℂ, 1 / 2 < s.re → LFunction χ s ≠ 0 := by
    intro N _ χ hχ
    obtain ⟨hRH, hL⟩ := riemannHypothesis_of_one_char_bound χ hχ 1 1 le_rfl 1 (Or.inl rfl)
      (fun ε hε => by simpa only [one_mul, Nat.cast_one] using hbound N χ hχ ε hε) (hreal N χ hχ)
    exact ⟨hRH, hL one_ne_zero⟩
  obtain ⟨χ3, hχ3⟩ := exists_ne_one_mod_three
  have hRH := (door 3 χ3 hχ3).1
  intro N _ χ s hs hχs
  by_cases hχ : χ = 1
  · subst hχ
    have hs1 : s ≠ 1 := hχs.resolve_left (not_not.2 rfl)
    change LFunctionTrivChar N s ≠ 0
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs1]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p hp => ?_) (riemannZeta_ne_zero_of_rh hRH hs hs1)
    exact one_sub_prime_cpow_ne_zero_of_re_pos (by linarith) (Nat.prime_of_mem_primeFactors hp)
  · exact (door N χ hχ).2 s hs

/-- **The live path's open statement from the one-sided bounds.** Under the hypotheses of
`everyCharacter_of_char_bounds`, for every `n ≥ 3` with `PFLevel n`, every window `g` of `IsWindow (n+1)` with
`poleMoment g = 0` has `0 ≤ weilForm n g`. On the proof path it is `widen_core_ge_three` reached through the family door
and the sealed `AlpoClose` door. -/
theorem widen_core_ge_three_of_char_bounds
    (hbound : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gz x + 2 * (gChi χ x).re ≤ C * x ^ (1 / 2 + ε))
    (hreal : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction χ (t : ℂ) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) (hpf : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.AlpoClose.widen_core_ge_three_of_everyCharacter (everyCharacter_of_char_bounds hbound hreal) n hn hpf

end EveryCharacter

end RH.FamilyDoor

#print axioms RH.FamilyDoor.everyCharacter_of_char_bounds
#print axioms RH.FamilyDoor.widen_core_ge_three_of_char_bounds
#print axioms RH.FamilyDoor.riemannHypothesis_of_one_char_bound
