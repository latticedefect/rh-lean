import FullConvolutionLog
import FullConvolutionKernel
import FullConvolutionDescent

/-! Finite arithmetic mass and the full original convolution estimate. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem log_le_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hy.le] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith

theorem sqrt_reciprocal_step {k : ℕ} (hk : 1 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ)) ≤
      2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1 : ℕ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  let a := Real.sqrt (k : ℝ)
  let b := Real.sqrt ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hk0
  have hb : 0 < b := Real.sqrt_pos.mpr hk1
  have ha2 : a^2 = k := Real.sq_sqrt hk0.le
  have hb2 : b^2 = (k + 1 : ℕ) := Real.sq_sqrt hk1.le
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k + 1))
  have hid : (b - a) * (b + a) = 1 := by push_cast at hb2; nlinarith
  have hfac : a * (b + a) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    have ht := mul_le_mul_of_nonneg_right hab hb.le
    push_cast at hb2 ⊢
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr hab)
  have hid' := congrArg (fun t : ℝ => a * t) hid
  have hh' : a ≤ 2 * ((k + 1 : ℕ) : ℝ) * (b - a) := by nlinarith
  change 1 / (((k + 1 : ℕ) : ℝ) * b) ≤ 2 * (1 / a - 1 / b)
  have he : 2 * (1 / a - 1 / b) = (2 * (b - a)) / (a * b) := by
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hk1 hb) (mul_pos ha hb)).mpr
  have hh'' := mul_le_mul_of_nonneg_right hh' hb.le
  nlinarith

@[simp] theorem Lr_apply (n : ℕ) : Lr n = vonMangoldt n / (n : ℝ)^2 := by
  simp [Lr, r_apply, div_eq_mul_inv]

theorem Lr_nonneg (n : ℕ) : 0 ≤ Lr n := by
  rw [Lr_apply]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

theorem Lr_le_sqrt_term {n : ℕ} (hn : 0 < n) :
    Lr n ≤ 1 / ((n : ℝ) * Real.sqrt n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  rw [Lr_apply]
  calc
    _ ≤ Real.sqrt n / (n : ℝ)^2 := div_le_div_of_nonneg_right
      (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_sqrt hn0)) (sq_nonneg _)
    _ = _ := by
      field_simp [hn0.ne', hs.ne']
      nlinarith [Real.sq_sqrt hn0.le]

theorem Lr_partial_refined {N : ℕ} (hN : 1 ≤ N) :
    (∑ q ∈ Icc 1 N, Lr q) ≤ 2 - 2 / Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hs := sqrt_reciprocal_step hN
    have ht := Lr_le_sqrt_term (by omega : 0 < N + 1)
    simp only [div_eq_mul_inv] at hs ht ih ⊢
    nlinarith

theorem Lr_partial_le_two (N : ℕ) : (∑ q ∈ Icc 1 N, Lr q) ≤ 2 := by
  by_cases hN : 1 ≤ N
  · apply (Lr_partial_refined hN).trans
    have : 0 ≤ 2 / Real.sqrt N := by positivity
    linarith
  · have : N = 0 := by omega
    simp [this]

theorem c_E_abs_partial_le (e N : ℕ) : (∑ d ∈ Icc 1 N, |c_E e d|) ≤ C_E e := by
  unfold C_E
  calc
    _ = ∑ d ∈ Icc 1 (min N e), |c d| := by
      simp only [c_E_apply, apply_ite, abs_zero, ← Finset.sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Icc, le_min_iff]
      tauto
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (min_le_right _ _)) (fun d _ _ => abs_nonneg _)

theorem C_E_nonneg (e : ℕ) : 0 ≤ C_E e := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem D_c_E_abs_partial_le {e : ℕ} (he : 1 ≤ e) (N : ℕ) :
    (∑ d ∈ Icc 1 N, |D (c_E e) d|) ≤ Real.log e * C_E e := by
  calc
    _ ≤ ∑ d ∈ Icc 1 N, Real.log e * |c_E e d| := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hde : d ≤ e
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
        rw [D_apply, abs_mul, abs_of_nonneg (Real.log_nonneg hd1)]
        exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) (by exact_mod_cast hde)) (abs_nonneg _)
      · simp [D_apply, c_E_apply, hde]
    _ = Real.log e * ∑ d ∈ Icc 1 N, |c_E e d| := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (c_E_abs_partial_le e N)
      (Real.log_nonneg (by exact_mod_cast he))

def dilatedReader (x w : ℝ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ Ico ⌈x / (d : ℝ)⌉₊ ⌈w * x / (d : ℝ)⌉₊, V282.kW x w (d * m) * g m

theorem weighted_convolution_reindex {x w : ℝ} (hx : 0 < x)
    (f g : ArithmeticFunction ℝ) :
    V282.deltaW x w (fun n => (f * g) n) =
      ∑ d ∈ Icc 1 ⌈w * x⌉₊, f d * dilatedReader x w g d := by
  unfold V282.deltaW dilatedReader
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun z _ => ⟨z.2.1, z.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d, m⟩ hz
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hnA, hdm, hn0⟩ := hz
    have hd0 : d ≠ 0 := by intro hd; subst d; simp at hdm; exact hn0 hdm.symm
    have hd1 : 1 ≤ d := by omega
    have hdN : d ≤ ⌈w * x⌉₊ := by
      have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨m, hdm.symm⟩
      have hnN := Nat.lt_ceil.mpr ((V282.mem_blk x w n).mp hnA).2
      omega
    have hdmA : d * m ∈ V282.blk x w := by rwa [hdm]
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd1, hdN⟩, (dilation_mem (d := d) (Nat.pos_of_ne_zero hd0)).mpr hdmA⟩
  · rintro ⟨n, d, m⟩ hz ⟨n', d', m'⟩ hz' heq
    have hd : d = d' := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) heq
    have hm : m = m' := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) heq
    subst d'
    subst m'
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz hz'
    have hn : n = n' := hz.2.1.symm.trans hz'.2.1
    subst n'
    rfl
  · rintro ⟨d, m⟩ hz
    obtain ⟨hd, hm⟩ := mem_sigma.mp hz
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdmA := (dilation_mem hd0).mp hm
    have hdm0 : d * m ≠ 0 := by exact_mod_cast (V282.pos_of_mem_blk hx hdmA).ne'
    refine ⟨⟨d * m, (d, m)⟩, ?_, rfl⟩
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal]
    exact ⟨hdmA, trivial, hdm0⟩
  · rintro ⟨n, d, m⟩ hz
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    change V282.kW x w n * (f d * g m) = f d * (V282.kW x w (d * m) * g m)
    rw [← hz.2.1]
    ring

theorem dilated_zeta_reader {x w : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    dilatedReader x w zetaAF d =
      ∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), V282.kW x w n := by
  unfold dilatedReader
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨(dilation_mem hd).mp hm, dvd_mul_right d m⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    obtain ⟨hnA, m, hdm⟩ := mem_filter.mp hn
    refine ⟨m, ?_, hdm.symm⟩
    exact (dilation_mem hd).mpr (by rwa [← hdm])
  · intro m hm
    have hdm := V282.pos_of_mem_blk hx ((dilation_mem hd).mp hm)
    have hm0 : m ≠ 0 := by intro h; simp [h] at hdm
    rw [zetaAF_apply hm0, mul_one]

theorem convolution_prefix_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    (f g : ArithmeticFunction ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ T : ℝ, 0 ≤ T → |prefixSum g T| ≤ B) :
    |V282.deltaW x w (fun n => (f * g) n)| ≤
      (4 * B * (7 / Real.sqrt x)) * ∑ d ∈ Icc 1 ⌈w * x⌉₊, |f d| := by
  rw [weighted_convolution_reindex (by linarith) f g]
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌈w * x⌉₊, |f d * dilatedReader x w g d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 ⌈w * x⌉₊, |f d| * (4 * B * (7 / Real.sqrt x)) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (dilation_kernel_bound hx hw (by have := (mem_Icc.mp hd).1; omega) g hB hg) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem convolution_zeta_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    (f : ArithmeticFunction ℝ) :
    |V282.deltaW x w (fun n => (f * zetaAF) n)| ≤
      (4 * (7 / Real.sqrt x)) * ∑ d ∈ Icc 1 ⌈w * x⌉₊, |f d| := by
  rw [weighted_convolution_reindex (by linarith) f zetaAF]
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌈w * x⌉₊, |f d * dilatedReader x w zetaAF d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 ⌈w * x⌉₊, |f d| * (4 * (7 / Real.sqrt x)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
      rw [abs_mul, dilated_zeta_reader (by linarith) hd0]
      exact mul_le_mul_of_nonneg_left (progression_kernel_bound hx hw hd0) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem c_E_Lr_abs_partial_le (e N : ℕ) :
    (∑ n ∈ Icc 1 N, |(c_E e * Lr) n|) ≤ 2 * C_E e := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, |c_E e d| * Lr (n / d) := by
      apply Finset.sum_le_sum
      intro n _
      rw [mul_apply_divisors]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul, abs_of_nonneg (Lr_nonneg _)]
    _ = ∑ d ∈ Icc 1 N, |c_E e d| * (∑ m ∈ Icc 1 (N / d), Lr m) := by
      rw [sum_divisor_reindex N (fun d m => |c_E e d| * Lr m)]
      simp only [Finset.mul_sum]
    _ ≤ ∑ d ∈ Icc 1 N, |c_E e d| * 2 := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (Lr_partial_le_two _) (abs_nonneg _)
    _ ≤ 2 * C_E e := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (c_E_abs_partial_le e N) (by norm_num)

theorem reader_add (x w : ℝ) (f g : ArithmeticFunction ℝ) :
    V282.deltaW x w (fun n => (f + g) n) = V282.deltaW x w f + V282.deltaW x w g := by
  simp [V282.deltaW, ArithmeticFunction.add_apply, mul_add, Finset.sum_add_distrib]

theorem reader_sub (x w : ℝ) (f g : ArithmeticFunction ℝ) :
    V282.deltaW x w (fun n => (f - g) n) = V282.deltaW x w f - V282.deltaW x w g := by
  change (∑ n ∈ V282.blk x w, V282.kW x w n * (f n - g n)) = _
  simp [V282.deltaW, mul_sub, Finset.sum_sub_distrib]

theorem reader_scale (x w t : ℝ) (f : ArithmeticFunction ℝ) :
    V282.deltaW x w (scale t f) = t * V282.deltaW x w f := by
  simp only [V282.deltaW, scale_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem log_term_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4) (e : ℕ) :
    |V282.deltaW x w (D (F_E e))| ≤
      5 * (7 / Real.sqrt x) * C_E e * (4 * Real.log (4 * x) + Real.log 4) := by
  have h := log_kernel_bound hx hw (F_E e) (mul_nonneg (by norm_num) (C_E_nonneg e))
    (prefix_F_E_abs_le e)
  simpa only [V282.deltaW, D_apply, mul_assoc, mul_left_comm, mul_comm] using h

theorem inverse_log_term_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    {e : ℕ} (he : 1 ≤ e) :
    |V282.deltaW x w (fun n => (D (c_E e) * F) n)| ≤
      20 * (7 / Real.sqrt x) * C_E e * Real.log e := by
  have hb := convolution_prefix_bound hx hw (D (c_E e)) F (by norm_num : (0 : ℝ) ≤ 5) prefix_F_abs_le
  have hh := mul_le_mul_of_nonneg_left (D_c_E_abs_partial_le he ⌈w * x⌉₊)
    (show 0 ≤ 4 * 5 * (7 / Real.sqrt x) by positivity)
  exact hb.trans (hh.trans_eq (by ring))

theorem F_E_Lr_term_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4) (e : ℕ) :
    |V282.deltaW x w (fun n => (F_E e * Lr) n)| ≤ 40 * (7 / Real.sqrt x) * C_E e := by
  have hC := C_E_nonneg e
  rw [mul_comm (F_E e) Lr]
  have hb := convolution_prefix_bound hx hw Lr (F_E e)
    (mul_nonneg (by norm_num) (C_E_nonneg e)) (prefix_F_E_abs_le e)
  simp_rw [abs_of_nonneg (Lr_nonneg _)] at hb
  have hh := mul_le_mul_of_nonneg_left (Lr_partial_le_two ⌈w * x⌉₊)
    (show 0 ≤ 4 * (5 * C_E e) * (7 / Real.sqrt x) by positivity)
  exact hb.trans (hh.trans_eq (by ring))

theorem G_E_Lr_term_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4) (e : ℕ) :
    |V282.deltaW x w (fun n => (G_E e * Lr) n)| ≤ 8 * (7 / Real.sqrt x) * C_E e := by
  have heq : G_E e * Lr = (c_E e * Lr) * zetaAF := by unfold G_E; ring
  rw [heq]
  have hb := convolution_zeta_bound hx hw (c_E e * Lr)
  have hh := mul_le_mul_of_nonneg_left (c_E_Lr_abs_partial_le e ⌈w * x⌉₊)
    (show 0 ≤ 4 * (7 / Real.sqrt x) by positivity)
  exact hb.trans (hh.trans_eq (by ring))

theorem full_reader_identity (x w : ℝ) :
    fullWeighted x w = V282.deltaW x w (D (F_E (E x))) -
      V282.deltaW x w (fun n => (D (c_E (E x)) * F) n) +
      V282.deltaW x w (fun n => (F_E (E x) * Lr) n) +
      lambda * V282.deltaW x w (fun n => (G_E (E x) * Lr) n) := by
  have heq : vonMangoldt * F_E (E x) = D (F_E (E x)) - D (c_E (E x)) * F +
      F_E (E x) * Lr + scale lambda (G_E (E x) * Lr) := by
    rw [full_convolution_identity, scale_mul]
    ring
  unfold fullWeighted
  rw [heq, reader_add, reader_add, reader_sub, reader_scale]

theorem full_four_term_bound {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |fullWeighted x w| ≤
      5 * (7 / Real.sqrt x) * C_E (E x) * (4 * Real.log (4 * x) + Real.log 4) +
      20 * (7 / Real.sqrt x) * C_E (E x) * Real.log (E x) +
      80 * (7 / Real.sqrt x) * C_E (E x) := by
  have hx128 : 128 ≤ x := by linarith
  have he : 1 ≤ E x := le_trans (by norm_num) (sixteen_le_E hx)
  have h1 := log_term_bound hx128 hw (E x)
  have h2 := inverse_log_term_bound hx128 hw he
  have h3 := F_E_Lr_term_bound hx128 hw (E x)
  have h4 := G_E_Lr_term_bound hx128 hw (E x)
  have hC := C_E_nonneg (E x)
  have h4' : |lambda * V282.deltaW x w (fun n => (G_E (E x) * Lr) n)| ≤
      40 * (7 / Real.sqrt x) * C_E (E x) := by
    rw [abs_mul, abs_of_pos lambda_pos]
    calc
      _ ≤ lambda * (8 * (7 / Real.sqrt x) * C_E (E x)) :=
        mul_le_mul_of_nonneg_left h4 lambda_pos.le
      _ ≤ 5 * (8 * (7 / Real.sqrt x) * C_E (E x)) :=
        mul_le_mul_of_nonneg_right lambda_lt_five.le (by positivity)
      _ = _ := by ring
  rw [full_reader_identity]
  have htri := abs_add_le
    (V282.deltaW x w (D (F_E (E x))) - V282.deltaW x w (fun n => (D (c_E (E x)) * F) n) +
      V282.deltaW x w (fun n => (F_E (E x) * Lr) n))
    (lambda * V282.deltaW x w (fun n => (G_E (E x) * Lr) n))
  have htri2 := abs_add_le
    (V282.deltaW x w (D (F_E (E x))) - V282.deltaW x w (fun n => (D (c_E (E x)) * F) n))
    (V282.deltaW x w (fun n => (F_E (E x) * Lr) n))
  have htri3 := abs_sub (V282.deltaW x w (D (F_E (E x))))
    (V282.deltaW x w (fun n => (D (c_E (E x)) * F) n))
  linarith

theorem log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem log2_mul_log_two_le {e : ℕ} (he : 1 ≤ e) :
    (Nat.log2 e : ℝ) * Real.log 2 ≤ Real.log e := by
  have hp : 2 ^ Nat.log2 e ≤ e := (Nat.le_log2 (by omega : e ≠ 0)).mp le_rfl
  have hp' : (2 : ℝ) ^ Nat.log2 e ≤ e := by exact_mod_cast hp
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 e) hp'
  rwa [Real.log_pow] at hh

theorem log_E_le_half {x : ℝ} (hx : 256 ≤ x) : Real.log (E x) ≤ Real.log (4 * x) / 2 := by
  have he : 1 ≤ E x := le_trans (by norm_num) (sixteen_le_E hx)
  have he0 : (0 : ℝ) < E x := by exact_mod_cast (by omega : 0 < E x)
  have hx0 : 0 < x := by linarith
  have hl := Real.log_le_log he0 (E_le_sqrt x)
  rw [Real.log_sqrt hx0.le] at hl
  have hx4 := Real.log_le_log hx0 (show x ≤ 4 * x by linarith)
  linarith

theorem J_E_le_log {x : ℝ} (hx : 256 ≤ x) : (J (E x) : ℝ) ≤ 1 + Real.log (4 * x) := by
  have he : 1 ≤ E x := le_trans (by norm_num) (sixteen_le_E hx)
  have hp := log2_mul_log_two_le he
  have hl := log_E_le_half hx
  have h2 := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (Nat.log2 (E x)))
  unfold J
  push_cast
  linarith

theorem kernel_mass_bound {x : ℝ} (hx : 256 ≤ x) :
    (7 / Real.sqrt x) * C_E (E x) ≤ 7 * (1 + Real.log (4 * x)) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hc : C_E (E x) ≤ Real.sqrt x * (1 + Real.log (4 * x)) :=
    (C_E_le_mul_J (E x)).trans (mul_le_mul (E_le_sqrt x) (J_E_le_log hx)
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 7 / Real.sqrt x by positivity)
  calc
    _ ≤ (7 / Real.sqrt x) * (Real.sqrt x * (1 + Real.log (4 * x))) := hh
    _ = _ := by field_simp

/-- The unconditional full630 estimate for both actual widths and all real
parents at least256, retaining the original coefficients and ceiling block. -/
theorem fullWeighted_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |fullWeighted x w| ≤ 630 * (1 + Real.log (4 * x))^2 := by
  let L := Real.log (4 * x)
  let A := (7 / Real.sqrt x) * C_E (E x)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (C_E_nonneg _)
  have hfour := full_four_term_bound hx hw
  have hlog := log_E_le_half hx
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h := log_le_sqrt (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  have hmid : |fullWeighted x w| ≤ A * (30 * L + 90) := by
    have hE := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 20 * A by positivity)
    have h4 := mul_le_mul_of_nonneg_left hlog4 (show 0 ≤ 5 * A by positivity)
    dsimp [A, L] at hE h4 ⊢
    nlinarith
  have hmass := kernel_mass_bound hx
  calc
    _ ≤ A * (30 * L + 90) := hmid
    _ ≤ (7 * (1 + L)) * (30 * L + 90) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ ≤ 630 * (1 + Real.log (4 * x))^2 := by dsimp [L] at hL ⊢; nlinarith

/-- The original reader plus every lower column has the same full630 bound. -/
theorem combined_reader_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V282.deltaW x w vonMangoldt +
      ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q| ≤
      630 * (1 + Real.log (4 * x))^2 := by
  rw [exact_descent w hx]
  exact fullWeighted_abs_le hx hw

theorem compensated_reader_eq {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V282.deltaW x w (fun n => vonMangoldt n - 1) = V282.deltaW x w vonMangoldt := by
  simp only [V282.deltaW, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [V282.kW_sum_zero x w hx, sub_zero]

theorem compensated_combined_reader_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V282.deltaW x w (fun n => vonMangoldt n - 1) +
      ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q| ≤
      630 * (1 + Real.log (4 * x))^2 := by
  rw [compensated_reader_eq w (by linarith)]
  exact combined_reader_abs_le hx hw

end DesertTargetAudit.V295
