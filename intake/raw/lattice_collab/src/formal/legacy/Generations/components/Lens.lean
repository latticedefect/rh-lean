import Mathlib

/-!
# ζ's lens: the Riemann–Siegel theta, built from Euler's limit for `Γ`

`thetaSeq n t = (t/2) log n - Σ_{j ≤ n} arctan (t / (2j + 1/2)) - (t/2) log π` is the exact phase
of `π^{-s/2} Γ_n(s/2)` on `s = 1/2 + it`, where `Γ_n = Complex.GammaSeq` is Euler's product.

* `tendsto_thetaSeq`: `thetaSeq n t` converges; `rsTheta t` is its limit.
* `rsTheta_phase`: `e^{i θ(t)} = Γ_ℝ(1/2+it) / |Γ_ℝ(1/2+it)|` — so `θ` is the Riemann–Siegel theta.
* `rsTheta_rate`: for `1 ≤ a ≤ b`, `θ(b) - θ(a) ≥ (½ log (a/2π) - 1/a²)(b - a)`.
-/

open Real Filter Topology

namespace Generations

/-! ### Elementary arctan bounds -/

lemma lens_arctan_le_self {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  have h := image_sub_le_mul_sub_of_deriv_le (f := arctan) differentiable_arctan (C := 1)
    (fun y => by
      rw [Real.deriv_arctan]
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg y]) hx
  simpa using h

lemma lens_sub_arctan_le {x : ℝ} (hx : 0 ≤ x) : x - arctan x ≤ x ^ 3 := by
  have hpos : 0 ≤ arctan x := by simpa using arctan_mono hx
  have h1 : x / √(1 + x ^ 2) ≤ arctan x := by
    rw [← sin_arctan]; exact sin_le hpos
  have hsq : √(1 + x ^ 2) ≤ 1 + x ^ 2 := by
    calc √(1 + x ^ 2) ≤ √((1 + x ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      _ = 1 + x ^ 2 := Real.sqrt_sq (by positivity)
  have h2 : x / (1 + x ^ 2) ≤ x / √(1 + x ^ 2) :=
    div_le_div_of_nonneg_left hx (Real.sqrt_pos.mpr (by positivity)) hsq
  have h3 : x - x / (1 + x ^ 2) = x ^ 3 / (1 + x ^ 2) := by
    field_simp; ring
  have h4 : x ^ 3 / (1 + x ^ 2) ≤ x ^ 3 :=
    div_le_self (by positivity) (by nlinarith [sq_nonneg x])
  linarith

lemma lens_arg_eq_arctan {z : ℂ} (hz : 0 < z.re) : Complex.arg z = arctan (z.im / z.re) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg, arctan_tan]
  · linarith [neg_abs_le (Complex.arg z)]
  · linarith [le_abs_self (Complex.arg z)]

/-! ### The approximants and their limit -/

/-- Phase of `π^{-s/2} Γ_n(s/2)` at `s = 1/2 + it`. -/
noncomputable def thetaSeq (n : ℕ) (t : ℝ) : ℝ :=
  t / 2 * Real.log n - ∑ j ∈ Finset.range (n + 1), arctan (t / (2 * j + 1 / 2)) -
    t / 2 * Real.log π

/-- The Riemann–Siegel theta function. -/
noncomputable def rsTheta (t : ℝ) : ℝ := limUnder atTop (fun n => thetaSeq n t)

lemma thetaSeq_neg (n : ℕ) (t : ℝ) : thetaSeq n (-t) = -thetaSeq n t := by
  simp only [thetaSeq, neg_div, arctan_neg, Finset.sum_neg_distrib]
  ring

lemma thetaSeq_succ_sub (n : ℕ) (t : ℝ) :
    thetaSeq (n + 1) t - thetaSeq n t =
      t / 2 * (Real.log (n + 1) - Real.log n) - arctan (t / (2 * (n + 1) + 1 / 2)) := by
  simp only [thetaSeq, Finset.sum_range_succ _ (n + 1)]
  push_cast
  ring

lemma thetaSeq_incr_nonneg {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ thetaSeq (n + 1) t - thetaSeq n t := by
  rw [thetaSeq_succ_sub]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 1 / ((n : ℝ) + 1) ≤ Real.log (n + 1) - Real.log n := by
    rw [← Real.log_div (by positivity) hn'.ne']
    have h := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp; ring
    linarith
  have harc := lens_arctan_le_self (x := t / (2 * ((n : ℝ) + 1) + 1 / 2)) (by positivity)
  have hfrac : t / (2 * ((n : ℝ) + 1) + 1 / 2) ≤ t / 2 * (1 / ((n : ℝ) + 1)) := by
    rw [show t / 2 * (1 / ((n : ℝ) + 1)) = t / (2 * ((n : ℝ) + 1)) by field_simp]
    exact div_le_div_of_nonneg_left ht (by positivity) (by linarith)
  have hmul : t / 2 * (1 / ((n : ℝ) + 1)) ≤ t / 2 * (Real.log (n + 1) - Real.log n) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

lemma thetaSeq_incr_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    thetaSeq (n + 1) t - thetaSeq n t ≤ (5 * t + t ^ 3) / 8 * (1 / n - 1 / ((n : ℝ) + 1)) := by
  rw [thetaSeq_succ_sub]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  set x := t / (2 * ((n : ℝ) + 1) + 1 / 2) with hxdef
  have hx : 0 ≤ x := by positivity
  have harc := lens_sub_arctan_le hx
  have hlin : t / 2 * (Real.log (n + 1) - Real.log n) ≤ t / 2 * (1 / n) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h1 : t / 2 * (1 / n) - x ≤ 5 * t / 8 * (1 / n - 1 / ((n : ℝ) + 1)) := by
    have e : 5 * t / 8 * (1 / n - 1 / ((n : ℝ) + 1)) - (t / 2 * (1 / n) - x) =
        5 * t / 2 / (8 * n * (n + 1) * (2 * n + 5 / 2)) := by
      rw [hxdef]; field_simp; ring
    have : 0 ≤ 5 * t / 2 / (8 * n * (n + 1) * (2 * n + 5 / 2)) := by positivity
    linarith
  have h2 : x ^ 3 ≤ t ^ 3 / 8 * (1 / n - 1 / ((n : ℝ) + 1)) := by
    have e1 : x ^ 3 = t ^ 3 / (2 * n + 5 / 2) ^ 3 := by
      rw [hxdef, div_pow]; congr 1; ring
    have e2 : t ^ 3 / 8 * (1 / n - 1 / ((n : ℝ) + 1)) = t ^ 3 / (8 * n * (n + 1)) := by
      field_simp; ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_pos hn0 hn0, mul_pos (mul_pos hn0 hn0) hn0]
  have : (5 * t + t ^ 3) / 8 * (1 / n - 1 / ((n : ℝ) + 1)) =
      5 * t / 8 * (1 / n - 1 / ((n : ℝ) + 1)) + t ^ 3 / 8 * (1 / n - 1 / ((n : ℝ) + 1)) := by
    ring
  linarith

lemma thetaSeq_le_bound {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    thetaSeq (n + 1) t ≤ thetaSeq 1 t + (5 * t + t ^ 3) / 8 * (1 - 1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := thetaSeq_incr_le (n := k + 1) (by omega) ht
    push_cast at h ih ⊢
    have e : (5 * t + t ^ 3) / 8 * (1 - 1 / ((k : ℝ) + 1 + 1)) =
        (5 * t + t ^ 3) / 8 * (1 - 1 / ((k : ℝ) + 1)) +
          (5 * t + t ^ 3) / 8 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1)) := by ring
    linarith

lemma exists_tendsto_thetaSeq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∃ L, Tendsto (fun n => thetaSeq n t) atTop (𝓝 L) := by
  have hmono : Monotone (fun n => thetaSeq (n + 1) t) := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    have := thetaSeq_incr_nonneg (n := n + 1) (by omega) ht
    linarith
  have hbdd : BddAbove (Set.range fun n => thetaSeq (n + 1) t) := by
    refine ⟨thetaSeq 1 t + (5 * t + t ^ 3) / 8, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := thetaSeq_le_bound ht n
    have hK : 0 ≤ (5 * t + t ^ 3) / 8 := by positivity
    have h1 : (1 : ℝ) - 1 / ((n : ℝ) + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have := mul_le_of_le_one_right hK h1
    linarith
  exact ⟨_, (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup hmono hbdd)⟩

theorem tendsto_thetaSeq (t : ℝ) : Tendsto (fun n => thetaSeq n t) atTop (𝓝 (rsTheta t)) := by
  apply tendsto_nhds_limUnder
  rcases le_or_gt 0 t with ht | ht
  · exact exists_tendsto_thetaSeq_of_nonneg ht
  · obtain ⟨L, hL⟩ := exists_tendsto_thetaSeq_of_nonneg (t := -t) (by linarith)
    refine ⟨-L, ?_⟩
    have := hL.neg
    simpa [thetaSeq_neg] using this

/-! ### Speed of the approximants -/

lemma hasDerivAt_arctan_div {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun t => arctan (t / c)) (c / (c ^ 2 + t ^ 2)) t := by
  have h := ((hasDerivAt_id t).div_const c).arctan
  convert h using 1
  simp only [id]
  field_simp

/-- Exact speed of `thetaSeq n`. -/
noncomputable def thetaSeqDeriv (n : ℕ) (t : ℝ) : ℝ :=
  1 / 2 * Real.log n - ∑ j ∈ Finset.range (n + 1), (2 * j + 1 / 2) / ((2 * j + 1 / 2) ^ 2 + t ^ 2) -
    1 / 2 * Real.log π

lemma hasDerivAt_thetaSeq (n : ℕ) (t : ℝ) : HasDerivAt (thetaSeq n) (thetaSeqDeriv n t) t := by
  have hs : HasDerivAt (fun t => ∑ j ∈ Finset.range (n + 1), arctan (t / (2 * j + 1 / 2)))
      (∑ j ∈ Finset.range (n + 1), (2 * j + 1 / 2) / ((2 * j + 1 / 2) ^ 2 + t ^ 2)) t :=
    HasDerivAt.fun_sum (fun j _ => hasDerivAt_arctan_div (by positivity) t)
  have h1 : HasDerivAt (fun t : ℝ => t / 2 * Real.log n) (1 / 2 * Real.log n) t := by
    simpa using ((hasDerivAt_id t).div_const 2).mul_const (Real.log n)
  have h2 : HasDerivAt (fun t : ℝ => t / 2 * Real.log π) (1 / 2 * Real.log π) t := by
    simpa using ((hasDerivAt_id t).div_const 2).mul_const (Real.log π)
  exact (h1.sub hs).sub h2

/-- `log A - log B ≥ 2 (A - B) / (A + B)` for `0 < B ≤ A`. -/
lemma lens_log_sub_log_ge {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    2 * (A - B) / (A + B) ≤ Real.log A - Real.log B := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  set x := (A - B) / (A + B) with hxdef
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [hxdef, div_lt_one (by linarith)]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have h1x : 1 + x = 2 * A / (A + B) := by rw [hxdef]; field_simp; ring
  have h1mx : 1 - x = 2 * B / (A + B) := by rw [hxdef]; field_simp; ring
  have hlog : Real.log (1 + x) - Real.log (1 - x) = Real.log A - Real.log B := by
    rw [← Real.log_div (by linarith) (by linarith),
      show (1 + x) / (1 - x) = A / B by rw [h1x, h1mx]; field_simp,
      Real.log_div hA.ne' hB.ne']
  rw [hlog] at hs
  have h0 := le_hasSum hs 0 (fun j _ => mul_nonneg (by positivity) (pow_nonneg hx0 _))
  have e : 2 * (A - B) / (A + B) = 2 * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * x ^ (2 * 0 + 1) := by
    rw [hxdef]; simp; ring
  linarith

/-- One term of the speed sum is dominated by a telescoping difference. -/
lemma lens_term_le {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) :
    c / (c ^ 2 + t ^ 2) ≤
      (1 / 4 * Real.log ((c + 1) ^ 2 + t ^ 2) - 1 / ((c + 1) ^ 2 + t ^ 2)) -
        (1 / 4 * Real.log ((c - 1) ^ 2 + t ^ 2) - 1 / ((c - 1) ^ 2 + t ^ 2)) := by
  set A := (c + 1) ^ 2 + t ^ 2 with hAdef
  set B := (c - 1) ^ 2 + t ^ 2 with hBdef
  set w := c ^ 2 + t ^ 2 with hwdef
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hw : 1 ≤ w := by rw [hwdef]; nlinarith [sq_nonneg c]
  have hB : 0 < B := by rw [hBdef]; nlinarith [sq_nonneg (c - 1)]
  have hA : 0 < A := by rw [hAdef]; nlinarith [sq_nonneg (c + 1)]
  have hAB : A - B = 4 * c := by rw [hAdef, hBdef]; ring
  have hApB : A + B = 2 * (w + 1) := by rw [hAdef, hBdef, hwdef]; ring
  have hBA : B ≤ A := by linarith
  have hlog := lens_log_sub_log_ge hB hBA
  have h1 : c / (w + 1) ≤ 1 / 4 * (Real.log A - Real.log B) := by
    have e : 2 * (A - B) / (A + B) = 4 * (c / (w + 1)) := by
      rw [hAB, hApB]; field_simp
    linarith
  have h2 : c / w - c / (w + 1) ≤ 1 / B - 1 / A := by
    have e1 : c / w - c / (w + 1) = c / (w * (w + 1)) := by field_simp; ring
    have e2 : 1 / B - 1 / A = 4 * c / (A * B) := by
      rw [div_sub_div _ _ hB.ne' hA.ne', one_mul, mul_one, hAB, mul_comm B A]
    have hprod : A * B = (w + 1) ^ 2 - 4 * c ^ 2 := by rw [hAdef, hBdef, hwdef]; ring
    have hABle : A * B ≤ 4 * (w * (w + 1)) := by
      rw [hprod]; nlinarith [sq_nonneg c]
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hABle hc
    linarith
  linarith

/-- The full speed sum, telescoped. -/
lemma lens_sum_le {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 1 / 2) / ((2 * j + 1 / 2) ^ 2 + t ^ 2) ≤
      1 / 4 * Real.log ((2 * n + 3 / 2) ^ 2 + t ^ 2) - 1 / 4 * Real.log (1 / 4 + t ^ 2) +
        1 / (1 / 4 + t ^ 2) := by
  set F : ℕ → ℝ := fun j =>
    1 / 4 * Real.log ((2 * (j : ℝ) - 1 / 2) ^ 2 + t ^ 2) - 1 / ((2 * (j : ℝ) - 1 / 2) ^ 2 + t ^ 2)
    with hF
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (2 * (j : ℝ) + 1 / 2) / ((2 * j + 1 / 2) ^ 2 + t ^ 2) ≤ F (j + 1) - F j := by
    intro j _
    have e1 : 2 * ((j + 1 : ℕ) : ℝ) - 1 / 2 = (2 * j + 1 / 2) + 1 := by push_cast; ring
    have e2 : 2 * (j : ℝ) - 1 / 2 = (2 * j + 1 / 2) - 1 := by ring
    simp only [hF, e1, e2]
    exact lens_term_le (by positivity) ht
  have hF0 : F 0 = 1 / 4 * Real.log (1 / 4 + t ^ 2) - 1 / (1 / 4 + t ^ 2) := by
    simp only [hF]; norm_num
  have hFn : F (n + 1) ≤ 1 / 4 * Real.log ((2 * n + 3 / 2) ^ 2 + t ^ 2) := by
    simp only [hF]
    have e : 2 * ((n + 1 : ℕ) : ℝ) - 1 / 2 = 2 * n + 3 / 2 := by push_cast; ring
    rw [e]
    have : 0 ≤ 1 / ((2 * (n : ℝ) + 3 / 2) ^ 2 + t ^ 2) := by positivity
    linarith
  calc ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 1 / 2) / ((2 * j + 1 / 2) ^ 2 + t ^ 2)
      ≤ ∑ j ∈ Finset.range (n + 1), (F (j + 1) - F j) := Finset.sum_le_sum hterm
    _ = F (n + 1) - F 0 := Finset.sum_range_sub F (n + 1)
    _ ≤ _ := by rw [hF0]; linarith

/-- Lower bound for the speed of `thetaSeq n` on `[a, b]`, `1 ≤ a`. -/
lemma thetaSeqDeriv_ge (n : ℕ) {a b t : ℝ} (ha : 1 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    1 / 2 * Real.log n - 1 / 4 * Real.log ((2 * n + 3 / 2) ^ 2 + b ^ 2) + 1 / 2 * Real.log a -
        1 / a ^ 2 - 1 / 2 * Real.log π ≤ thetaSeqDeriv n t := by
  unfold thetaSeqDeriv
  have ht1 : 1 ≤ t := le_trans ha hat
  have hs := lens_sum_le ht1 n
  have h1 : Real.log ((2 * n + 3 / 2) ^ 2 + t ^ 2) ≤ Real.log ((2 * n + 3 / 2) ^ 2 + b ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 1 / 2 * Real.log a ≤ 1 / 4 * Real.log (1 / 4 + t ^ 2) := by
    have e : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; push_cast; ring
    have l1 : Real.log (t ^ 2) ≤ Real.log (1 / 4 + t ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have l2 : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) hat
    linarith
  have h3 : 1 / (1 / 4 + t ^ 2) ≤ 1 / a ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

theorem thetaSeq_rate (n : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 / 2 * Real.log n - 1 / 4 * Real.log ((2 * n + 3 / 2) ^ 2 + b ^ 2) + 1 / 2 * Real.log a -
        1 / a ^ 2 - 1 / 2 * Real.log π) * (b - a) ≤ thetaSeq n b - thetaSeq n a := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hasDerivAt_thetaSeq n x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_thetaSeq n x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) a ⟨le_refl a, hab⟩ b ⟨hab, le_refl b⟩ hab
  rw [interior_Icc] at hx
  rw [(hasDerivAt_thetaSeq n x).deriv]
  exact thetaSeqDeriv_ge n ha hx.1.le hx.2.le

lemma tendsto_log_ratio (b : ℝ) :
    Tendsto (fun n : ℕ => 1 / 2 * Real.log n - 1 / 4 * Real.log ((2 * n + 3 / 2) ^ 2 + b ^ 2))
      atTop (𝓝 (-(1 / 2) * Real.log 2)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hq : Tendsto (fun n : ℕ => (2 + 3 / 2 * (1 / (n : ℝ))) ^ 2 + b ^ 2 * (1 / (n : ℝ)) ^ 2)
      atTop (𝓝 ((2 + 3 / 2 * 0) ^ 2 + b ^ 2 * 0 ^ 2)) :=
    (((tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul h0)).pow 2).add
      ((tendsto_const_nhds (x := b ^ 2)).mul (h0.pow 2))
  have hlog := (hq.log (by norm_num)).const_mul (-1 / 4)
  have hlim : -1 / 4 * Real.log ((2 + 3 / 2 * 0) ^ 2 + b ^ 2 * 0 ^ 2) = -(1 / 2) * Real.log 2 := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlim] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : (2 + 3 / 2 * (1 / (n : ℝ))) ^ 2 + b ^ 2 * (1 / (n : ℝ)) ^ 2 =
      ((2 * n + 3 / 2) ^ 2 + b ^ 2) / (n : ℝ) ^ 2 := by
    field_simp
  rw [hQ, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- **ζ's lens has speed at least `½ log (t/2π) - 1/t²`** (integrated form). -/
theorem rsTheta_rate {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2) * (b - a) ≤ rsTheta b - rsTheta a := by
  have hL := ((((tendsto_log_ratio b).add_const (1 / 2 * Real.log a)).sub_const (1 / a ^ 2)).sub_const
    (1 / 2 * Real.log π)).mul_const (b - a)
  have hθ := (tendsto_thetaSeq b).sub (tendsto_thetaSeq a)
  have h := le_of_tendsto_of_tendsto' hL hθ (fun n => thetaSeq_rate n ha hab)
  have ha0 : 0 < a := by linarith
  have e : Real.log (a / (2 * π)) = Real.log a - Real.log 2 - Real.log π := by
    rw [Real.log_div ha0.ne' (by positivity), Real.log_mul (by norm_num) pi_pos.ne']; ring
  rw [e]
  linarith

/-! ### Identification with `Γ_ℝ` -/

/-- Euler's approximant to `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`. -/
noncomputable def gammaRSeq (s : ℂ) (n : ℕ) : ℂ :=
  (π : ℂ) ^ (-s / 2) * Complex.GammaSeq (s / 2) n

lemma tendsto_gammaRSeq (s : ℂ) : Tendsto (gammaRSeq s) atTop (𝓝 (Complex.Gammaℝ s)) := by
  unfold gammaRSeq Complex.Gammaℝ
  exact (Complex.GammaSeq_tendsto_Gamma (s / 2)).const_mul _

/-- Polar form of Euler's approximant on the critical line: positive modulus, phase `thetaSeq`. -/
lemma gammaRSeq_polar {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∃ R : ℝ, 0 < R ∧ gammaRSeq (1 / 2 + t * Complex.I) n =
      (R : ℂ) * Complex.exp (thetaSeq n t * Complex.I) := by
  set z : ℂ := (1 / 2 + t * Complex.I) / 2 with hz
  have hn0 : (n : ℝ) ≠ 0 := by have : (0 : ℝ) < n := by exact_mod_cast hn
                               exact this.ne'
  -- each factor `z + j` in polar form
  have hfac : ∀ j : ℕ, z + j =
      ((‖z + j‖ : ℝ) : ℂ) * Complex.exp (((arctan (t / (2 * j + 1 / 2)) : ℝ) : ℂ) * Complex.I) := by
    intro j
    have hre : (z + j).re = 1 / 4 + j := by rw [hz]; simp; norm_num
    have him : (z + j).im = t / 2 := by rw [hz]; simp
    have harg : Complex.arg (z + j) = arctan (t / (2 * j + 1 / 2)) := by
      rw [lens_arg_eq_arctan (by rw [hre]; positivity), hre, him]
      congr 1; field_simp; ring
    rw [← harg, Complex.norm_mul_exp_arg_mul_I]
  set P : ℝ := ∏ j ∈ Finset.range (n + 1), ‖z + j‖ with hP
  set σ : ℝ := ∑ j ∈ Finset.range (n + 1), arctan (t / (2 * j + 1 / 2)) with hσ
  have hPpos : 0 < P := by
    rw [hP]
    apply Finset.prod_pos
    intro j _
    apply norm_pos_iff.mpr
    intro h
    have := congrArg Complex.re h
    rw [hz] at this; simp at this; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hprod : ∏ j ∈ Finset.range (n + 1), (z + j) =
      (P : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) := by
    rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_mul_distrib, ← Complex.exp_sum,
      hP, hσ]
    push_cast
    rw [Finset.sum_mul]
  have hpi : (π : ℂ) ^ (-z) = Complex.exp (((-(1 / 4) * Real.log π : ℝ) : ℂ)) *
      Complex.exp (((-(t / 2) * Real.log π : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pi_pos.ne'), ← Complex.exp_add,
      ← Complex.ofReal_log pi_pos.le, hz]
    congr 1; push_cast; ring
  have hnz : (n : ℂ) ^ z = Complex.exp ((((1 / 4) * Real.log n : ℝ) : ℂ)) *
      Complex.exp ((((t / 2) * Real.log n : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0), ← Complex.exp_add,
      show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_log (Nat.cast_nonneg n), hz]
    congr 1; push_cast; ring
  refine ⟨Real.exp (-(1 / 4) * Real.log π) * Real.exp ((1 / 4) * Real.log n) * (Nat.factorial n : ℝ) / P,
    by positivity, ?_⟩
  have hθ : (thetaSeq n t : ℂ) * Complex.I =
      ((-(t / 2) * Real.log π : ℝ) : ℂ) * Complex.I + (((t / 2) * Real.log n : ℝ) : ℂ) * Complex.I -
        (σ : ℂ) * Complex.I := by
    simp only [thetaSeq, hσ]; push_cast; ring
  have hneg : -(1 / 2 + t * Complex.I) / 2 = -z := by rw [hz]; ring
  unfold gammaRSeq Complex.GammaSeq
  rw [hneg, ← hz, hpi, hnz, hprod, hθ, Complex.exp_sub, Complex.exp_add]
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have hE := Complex.exp_ne_zero ((σ : ℂ) * Complex.I)
  push_cast
  field_simp

/-- **`θ` is the Riemann–Siegel theta:** `e^{iθ(t)} = Γ_ℝ(1/2+it)/|Γ_ℝ(1/2+it)|`. -/
theorem rsTheta_phase (t : ℝ) :
    Complex.exp (rsTheta t * Complex.I) =
      Complex.Gammaℝ (1 / 2 + t * Complex.I) / (‖Complex.Gammaℝ (1 / 2 + t * Complex.I)‖ : ℂ) := by
  set s : ℂ := 1 / 2 + t * Complex.I with hs
  have hG0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs]; simp)
  have hN0 : (‖Complex.Gammaℝ s‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hG0)
  have hG := tendsto_gammaRSeq s
  have hnorm : Tendsto (fun n => (‖gammaRSeq s n‖ : ℂ)) atTop (𝓝 (‖Complex.Gammaℝ s‖ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hG.norm
  have hlim1 : Tendsto (fun n => gammaRSeq s n / (‖gammaRSeq s n‖ : ℂ)) atTop
      (𝓝 (Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ))) := hG.div hnorm hN0
  have hlim2 : Tendsto (fun n => Complex.exp (thetaSeq n t * Complex.I)) atTop
      (𝓝 (Complex.exp (rsTheta t * Complex.I))) :=
    (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_thetaSeq t)).mul_const Complex.I)
  refine tendsto_nhds_unique hlim2 (hlim1.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨R, hR, hpolar⟩ := gammaRSeq_polar hn t
  rw [hpolar]
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, mul_one]
  field_simp

end Generations
