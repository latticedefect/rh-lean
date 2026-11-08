import ProjectedKernel

/-!
Development of the literal projected-reader continuum comparison.
The definitions below retain the real half-open endpoints and the ordinary
arithmetic mean. No grid estimate or analytic limit is introduced as an axiom.
This file is an unfinished development module, not a released proof unit.
-/

noncomputable section
open Finset MeasureTheory
open scoped Interval

namespace DesertTargetAudit.V298.Continuum

def L (w : ℝ) : ℝ := Real.log w
def A (w : ℝ) : ℝ := 2 * (Real.sqrt w - 1)
def mean (w : ℝ) : ℝ := w * L w / (w - 1) - 1
def V (w : ℝ) : ℝ := ((w - 1)^2 - w * (L w)^2) / (w - 1)
def B (w : ℝ) : ℝ :=
  4 * L w * (Real.sqrt w - 1) - (Real.sqrt w + 1) * (L w)^2
def beta (w : ℝ) : ℝ := B w / V w
def kappa (w u : ℝ) : ℝ :=
  A w / u - L w / Real.sqrt u - beta w * (Real.log u - mean w)
def Y (x w : ℝ) : ℝ :=
  (1 / Real.sqrt x) * ∑ n ∈ V282.blk x w, V282.f n * kappa w ((n : ℝ) / x)

/-- Density-normalized sum on the original block, with no endpoint rounding. -/
def grid (x w : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, F ((n : ℝ) / x)) / x

def scaledMean (x w : ℝ) : ℝ := grid x w Real.log / grid x w (fun _ => 1)
def scaledVariance (x w : ℝ) : ℝ :=
  grid x w (fun u => (Real.log u)^2) -
    (grid x w Real.log)^2 / grid x w (fun _ => 1)
def scaledNumerator (x w : ℝ) : ℝ :=
  grid x w (fun u => 1 / Real.sqrt u) * grid x w (fun u => Real.log u / u) -
    grid x w (fun u => 1 / u) * grid x w (fun u => Real.log u / Real.sqrt u)
def scaledBeta (x w : ℝ) : ℝ := scaledNumerator x w / scaledVariance x w

theorem block_card_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < ((V282.blk x w).card : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hm : ⌈x⌉₊ ∈ V282.blk x w := by
    apply (V282.mem_blk x w _).mpr
    have hu := Nat.ceil_lt_add_one hx0.le
    have hl := mul_le_mul_of_nonneg_right hw2 hx0.le
    exact ⟨Nat.le_ceil x, by linarith⟩
  exact_mod_cast Finset.card_pos.mpr ⟨_, hm⟩

theorem block_ratio_bounds {x w : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    1 ≤ (n : ℝ) / x ∧ (n : ℝ) / x < w := by
  have h := (V282.mem_blk x w n).mp hn
  constructor
  · exact (le_div_iff₀ hx).mpr (by simpa using h.1)
  · exact (div_lt_iff₀ hx).mpr h.2

theorem log_ratio {x w : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : n ∈ V282.blk x w) :
    Real.log ((n : ℝ) / x) = Real.log n - Real.log x :=
  Real.log_div (V282.pos_of_mem_blk hx hn).ne' hx.ne'

theorem grid_one (x w : ℝ) :
    grid x w (fun _ => 1) = (V282.blk x w).card / x := by
  simp [grid]

theorem grid_one_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < grid x w (fun _ => 1) := by
  rw [grid_one]
  exact div_pos (block_card_pos hx hw) (by linarith)

theorem scaledMean_eq_sum {x w : ℝ} (hx : 0 < x) :
    scaledMean x w =
      (∑ n ∈ V282.blk x w, Real.log ((n : ℝ) / x)) / (V282.blk x w).card := by
  rw [scaledMean, grid_one, grid]
  exact div_div_div_cancel_right₀ hx.ne' _ _

/-- Exact cancellation of the parent logarithm, before taking any estimates. -/
theorem logMean_eq {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    logMean x w = Real.log x + scaledMean x w := by
  have hx0 : 0 < x := by linarith
  have hc := (block_card_pos hx hw).ne'
  rw [scaledMean_eq_sum hx0]
  rw [Finset.sum_congr rfl (fun n hn => log_ratio hx0 hn)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, logMean]
  field_simp [hc]
  ring

theorem ell_eq {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    ell x w n = Real.log ((n : ℝ) / x) - scaledMean x w := by
  rw [ell, logMean_eq hx hw, log_ratio (by linarith) hn]
  ring

theorem scaledMean_bounds {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 ≤ scaledMean x w ∧ scaledMean x w ≤ L w := by
  have hc := block_card_pos hx hw
  have hx0 : 0 < x := by linarith
  have hn : ∀ n ∈ V282.blk x w,
      0 ≤ Real.log ((n : ℝ) / x) ∧ Real.log ((n : ℝ) / x) ≤ L w := by
    intro n hn
    have h := block_ratio_bounds hx0 hn
    exact ⟨Real.log_nonneg h.1,
      Real.log_le_log (by linarith : 0 < (n : ℝ) / x) h.2.le⟩
  rw [scaledMean_eq_sum hx0]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun n hm => (hn n hm).1)) hc.le, ?_⟩
  apply (div_le_iff₀ hc).mpr
  have h := Finset.sum_le_sum (s := V282.blk x w) (fun n hm => (hn n hm).2)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h

theorem centered_sum_sq (s : Finset ℕ) (g : ℕ → ℝ) (hc : (s.card : ℝ) ≠ 0) :
    (∑ n ∈ s, (g n - (∑ j ∈ s, g j) / s.card)^2) =
      (∑ n ∈ s, (g n)^2) - (∑ n ∈ s, g n)^2 / s.card := by
  calc
    _ = ∑ n ∈ s, ((g n)^2 - 2 * ((∑ j ∈ s, g j) / s.card) * g n +
        ((∑ j ∈ s, g j) / s.card)^2) := by
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [hc]
      ring

theorem variance_eq {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    variance x w / x = scaledVariance x w := by
  have hx0 : 0 < x := by linarith
  have hc := (block_card_pos hx hw).ne'
  have he : variance x w =
      ∑ n ∈ V282.blk x w,
        (Real.log ((n : ℝ) / x) - scaledMean x w)^2 := by
    unfold variance
    apply Finset.sum_congr rfl
    intro n hn
    rw [ell_eq hx hw hn]
  rw [he, scaledMean_eq_sum hx0, centered_sum_sq _ _ hc]
  unfold scaledVariance
  rw [grid_one]
  unfold grid
  field_simp [hc, hx0.ne']

def varianceFloor : ℝ := (Real.log (7 / 5 : ℝ))^2 / 256

theorem varianceFloor_pos : 0 < varianceFloor := by
  unfold varianceFloor
  exact div_pos (sq_pos_of_pos (Real.log_pos (by norm_num))) (by norm_num)

theorem scaledVariance_lower {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    varianceFloor ≤ scaledVariance x w := by
  rw [← variance_eq hx hw]
  apply (le_div_iff₀ (by linarith : 0 < x)).mpr
  have h := variance_lower hx hw
  dsimp [varianceFloor]
  nlinarith

/-- The continuum denominator is positive at both literal widths. -/
theorem V_pos {w : ℝ} (hw : w = 2 ∨ w = 4) : 0 < V w := by
  have hl0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hl : Real.log (2 : ℝ) < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hls : (Real.log (2 : ℝ))^2 < (7 / 10 : ℝ)^2 := by nlinarith
  rcases hw with rfl | rfl
  · unfold V L
    norm_num
    nlinarith
  · have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    unfold V L
    rw [hlog]
    apply div_pos _ (by norm_num)
    nlinarith

theorem grid_one_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |grid x w (fun _ => 1) - (w - 1)| ≤ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hxx : x ≤ w * x := by nlinarith
  have hcx := Nat.ceil_lt_add_one hx0.le
  have hcwx := Nat.ceil_lt_add_one (by positivity : 0 ≤ w * x)
  have hlx := Nat.le_ceil x
  have hlwx := Nat.le_ceil (w * x)
  rw [grid_one, V282.blk, Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hxx)]
  rw [show ((⌈w * x⌉₊ : ℝ) - ⌈x⌉₊) / x - (w - 1) =
      (((⌈w * x⌉₊ : ℝ) - ⌈x⌉₊) - (w - 1) * x) / x by field_simp,
    abs_div, abs_of_pos hx0]
  apply div_le_div_of_nonneg_right _ hx0.le
  rw [abs_le]
  constructor <;> nlinarith

theorem grid_one_lower {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    (1 / 2 : ℝ) ≤ grid x w (fun _ => 1) := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  rw [grid_one]
  apply (le_div_iff₀ hx0).mpr
  have h := real_Ico_card_lower hx0.le (show x ≤ w * x by nlinarith)
  change w * x - x - 1 ≤ ((V282.blk x w).card : ℝ) at h
  nlinarith

/-- A unit-cell estimate; the hypotheses are analytic properties of F,
not assumed estimates of the intended grid sums. -/
theorem cell_error {F : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (ha : 1 ≤ a) (hb : b ≤ 5)
    (hcont : ContinuousOn F (Set.Icc 1 5))
    (hlip : ∀ u ∈ Set.Icc (1 : ℝ) 5, ∀ v ∈ Set.Icc (1 : ℝ) 5,
      |F u - F v| ≤ K * |u - v|)
    (hK : 0 ≤ K) :
    |(b - a) * F a - ∫ u in a..b, F u| ≤ K * (b - a)^2 := by
  have hf : IntervalIntegrable F volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hcont.mono (by intro u hu; exact ⟨ha.trans hu.1, hu.2.trans hb⟩))
  have he : (b - a) * F a - (∫ u in a..b, F u) =
      ∫ u in a..b, F a - F u := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hf]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := K * (b - a)) (f := fun u => F a - F u) (by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hu' : u ∈ Set.Icc (1 : ℝ) 5 := ⟨ha.trans hu.1.le, hu.2.trans hb⟩
      rw [Real.norm_eq_abs]
      calc
        _ ≤ K * |a - u| := hlip a ⟨ha, hab.trans hb⟩ u hu'
        _ = K * (u - a) := by rw [abs_of_nonpos (sub_nonpos.mpr hu.1.le)]; ring
        _ ≤ K * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 a) hK)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  nlinarith

theorem bounded_integral {F : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (ha : 1 ≤ a) (hb : b ≤ 5)
    (hbound : ∀ u ∈ Set.Icc (1 : ℝ) 5, |F u| ≤ M) :
    |∫ u in a..b, F u| ≤ M * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := M) (f := F) (by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      simpa only [Real.norm_eq_abs] using hbound u ⟨ha.trans hu.1.le, hu.2.trans hb⟩)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- Literal real endpoints, with two endpoint corrections and no integer-x premise. -/
theorem grid_error_of_lipschitz {F : ℝ → ℝ} {x w M K : ℝ}
    (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcont : ContinuousOn F (Set.Icc 1 5))
    (hbound : ∀ u ∈ Set.Icc (1 : ℝ) 5, |F u| ≤ M)
    (hlip : ∀ u ∈ Set.Icc (1 : ℝ) 5, ∀ v ∈ Set.Icc (1 : ℝ) 5,
      |F u - F v| ≤ K * |u - v|) :
    |grid x w F - ∫ u in (1 : ℝ)..w, F u| ≤ (2 * M + 4 * K) / x := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw with rfl | rfl <;> norm_num
  let p : ℕ := ⌈x⌉₊
  let q : ℕ := ⌈w * x⌉₊
  let a : ℝ := p / x
  let b : ℝ := q / x
  have hpq : p ≤ q := Nat.ceil_mono (by nlinarith)
  have hpa : 1 ≤ a := (le_div_iff₀ hx0).mpr (by simpa [p] using Nat.le_ceil x)
  have hpb : a - 1 ≤ 1 / x := by
    dsimp [a, p]
    have h := Nat.ceil_lt_add_one hx0.le
    apply (sub_le_iff_le_add).mpr
    rw [show 1 / x + 1 = (1 + x) / x by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hx0.le
  have hqb : w ≤ b := (le_div_iff₀ hx0).mpr (Nat.le_ceil (w * x))
  have hqc : b - w ≤ 1 / x := by
    dsimp [b, q]
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ w * x)
    apply (sub_le_iff_le_add).mpr
    rw [show 1 / x + w = (1 + w * x) / x by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hx0.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hpq) hx0.le
  have hb5 : b ≤ 5 := by
    have hi : 1 / x ≤ 1 := (div_le_one hx0).mpr (by linarith)
    linarith
  have hi : ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ 5 → IntervalIntegrable F volume u v := by
    intro u v hu huv hv
    exact ContinuousOn.intervalIntegrable_of_Icc huv
      (hcont.mono (by intro z hz; exact ⟨hu.trans hz.1, hz.2.trans hv⟩))
  have hcell : ∀ n ∈ Ico p q,
      |F ((n : ℝ) / x) / x - ∫ u in (n : ℝ) / x..((n + 1 : ℕ) : ℝ) / x, F u|
        ≤ K / x^2 := by
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hnlo : a ≤ (n : ℝ) / x :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn'.1) hx0.le
    have hnhi : ((n + 1 : ℕ) : ℝ) / x ≤ b :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show n + 1 ≤ q by omega)) hx0.le
    have hlen : ((n + 1 : ℕ) : ℝ) / x - n / x = 1 / x := by push_cast; ring
    have hnle : (n : ℝ) / x ≤ ((n + 1 : ℕ) : ℝ) / x := by
      rw [← sub_nonneg, hlen]
      positivity
    have h := cell_error hnle (hpa.trans hnlo) (hnhi.trans hb5) hcont hlip hK
    rw [hlen] at h
    rw [show (1 / x) * F ((n : ℝ) / x) = F ((n : ℝ) / x) / x by ring] at h
    convert h using 1
    ring
  have htel : (∑ n ∈ Ico p q,
      ∫ u in (n : ℝ) / x..((n + 1 : ℕ) : ℝ) / x, F u) = ∫ u in a..b, F u := by
    apply intervalIntegral.sum_integral_adjacent_intervals_Ico hpq
    intro n hn
    have hn' : p ≤ n ∧ n < q := hn
    apply hi
    · exact hpa.trans (div_le_div_of_nonneg_right (by exact_mod_cast hn'.1) hx0.le)
    · apply div_le_div_of_nonneg_right _ hx0.le
      exact_mod_cast Nat.le_succ n
    · exact (div_le_div_of_nonneg_right
        (by exact_mod_cast (show n + 1 ≤ q by omega)) hx0.le).trans hb5
  have hsum : |grid x w F - ∫ u in a..b, F u| ≤ 4 * K / x := by
    rw [grid, ← htel, Finset.sum_div]
    change |(∑ n ∈ Ico p q, F ((n : ℝ) / x) / x) -
      (∑ n ∈ Ico p q, ∫ u in (n : ℝ) / x..((n + 1 : ℕ) : ℝ) / x, F u)| ≤ _
    rw [← Finset.sum_sub_distrib]
    have hc : ((Ico p q).card : ℝ) ≤ 4 * x := by
      have h := V291.block_card_le_seven_halves (by linarith : 128 ≤ x) hw
      change ((Ico p q).card : ℝ) ≤ 7 / 2 * x at h
      linarith
    calc
      _ ≤ ∑ n ∈ Ico p q,
          |F ((n : ℝ) / x) / x - ∫ u in (n : ℝ) / x..((n + 1 : ℕ) : ℝ) / x, F u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ico p q, K / x^2 := Finset.sum_le_sum hcell
      _ = ((Ico p q).card : ℝ) * (K / x^2) := by simp
      _ ≤ (4 * x) * (K / x^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 4 * K / x := by field_simp
  have he1 := intervalIntegral.integral_add_adjacent_intervals
    (hi 1 a le_rfl hpa (hab.trans hb5)) (hi a b hpa hab hb5)
  have he2 := intervalIntegral.integral_add_adjacent_intervals
    (hi 1 w le_rfl (by linarith) (by linarith)) (hi w b (by linarith) hqb hb5)
  have hend : |(∫ u in a..b, F u) - ∫ u in (1 : ℝ)..w, F u| ≤ 2 * M / x := by
    have he : (∫ u in a..b, F u) - (∫ u in (1 : ℝ)..w, F u) =
        (∫ u in w..b, F u) - (∫ u in (1 : ℝ)..a, F u) := by linarith
    rw [he]
    calc
      _ ≤ |∫ u in w..b, F u| + |∫ u in (1 : ℝ)..a, F u| := abs_sub _ _
      _ ≤ M * (b - w) + M * (a - 1) :=
        add_le_add (bounded_integral hqb (by linarith) hb5 hbound)
          (bounded_integral hpa le_rfl (hab.trans hb5) hbound)
      _ ≤ M * (1 / x) + M * (1 / x) :=
        add_le_add (mul_le_mul_of_nonneg_left hqc hM) (mul_le_mul_of_nonneg_left hpb hM)
      _ = 2 * M / x := by ring
  calc
    _ ≤ |grid x w F - ∫ u in a..b, F u| +
        |(∫ u in a..b, F u) - ∫ u in (1 : ℝ)..w, F u| := abs_sub_le _ _ _
    _ ≤ 4 * K / x + 2 * M / x := add_le_add hsum hend
    _ = _ := by ring

theorem rpow_neg_half_eq_inv_sqrt {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt t := by
  rw [V282.rpow_neg_half ht]
  apply (div_eq_div_iff ht.ne' (Real.sqrt_pos.mpr ht).ne').mpr
  nlinarith [Real.sq_sqrt ht.le]

theorem inv_sqrt_ratio {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    1 / Real.sqrt (t / x) = Real.sqrt x / Real.sqrt t := by
  rw [Real.sqrt_div ht.le]
  field_simp

theorem sum_rpow_eq_grid {x w : ℝ} (hx : 0 < x) :
    (∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) =
      Real.sqrt x * grid x w (fun u => 1 / Real.sqrt u) := by
  have he : (∑ n ∈ V282.blk x w, 1 / Real.sqrt ((n : ℝ) / x)) =
      Real.sqrt x * ∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [inv_sqrt_ratio hx (V282.pos_of_mem_blk hx hn),
      rpow_neg_half_eq_inv_sqrt (V282.pos_of_mem_blk hx hn)]
    ring
  unfold grid
  rw [he]
  calc
    _ = x * (∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) / x := by
      field_simp
    _ = (Real.sqrt x)^2 *
        (∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) / x := by
      rw [Real.sq_sqrt hx.le]
    _ = _ := by ring

theorem grid_inv_eq_sum {x w : ℝ} (hx : 0 < x) :
    grid x w (fun u => 1 / u) = ∑ n ∈ V282.blk x w, 1 / (n : ℝ) := by
  unfold grid
  have he : (∑ n ∈ V282.blk x w, 1 / ((n : ℝ) / x)) =
      x * ∑ n ∈ V282.blk x w, 1 / (n : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    field_simp
  rw [he]
  field_simp

/-- Exact unprojected scale identity, with the original rpow weights retained. -/
theorem kW_eq_scaled {x w : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    V282.kW x w n = (1 / Real.sqrt x) *
      (grid x w (fun u => 1 / Real.sqrt u) / ((n : ℝ) / x) -
        grid x w (fun u => 1 / u) / Real.sqrt ((n : ℝ) / x)) := by
  have hn0 := V282.pos_of_mem_blk hx hn
  have hs := (Real.sqrt_pos.mpr hx).ne'
  have hns := (Real.sqrt_pos.mpr hn0).ne'
  rw [V282.kW_eq x w hx n hn, sum_rpow_eq_grid hx,
    ← grid_inv_eq_sum hx, rpow_neg_half_eq_inv_sqrt hn0,
    Real.sqrt_div hn0.le]
  field_simp [hs, hns, hx.ne', hn0.ne']
  ring_nf
  rw [Real.sq_sqrt hx.le]
  ring

theorem projectionNumerator_eq {x w : ℝ} (hx : 0 < x) :
    (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) =
      Real.sqrt x * scaledNumerator x w := by
  have hs := (Real.sqrt_pos.mpr hx).ne'
  have he : (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) =
      ∑ n ∈ V282.blk x w, V282.kW x w n * Real.log ((n : ℝ) / x) := by
    calc
      _ = (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) -
          (∑ n ∈ V282.blk x w, V282.kW x w n) * Real.log x := by
        rw [V282.kW_sum_zero x w hx, zero_mul, sub_zero]
      _ = _ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        rw [log_ratio hx hn]
        ring
  rw [he]
  calc
    _ = (1 / Real.sqrt x) *
        (grid x w (fun u => 1 / Real.sqrt u) *
          (∑ n ∈ V282.blk x w, Real.log ((n : ℝ) / x) / ((n : ℝ) / x)) -
         grid x w (fun u => 1 / u) *
          (∑ n ∈ V282.blk x w,
            Real.log ((n : ℝ) / x) / Real.sqrt ((n : ℝ) / x))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [kW_eq_scaled hx hn]
      ring
    _ = _ := by
      unfold scaledNumerator grid
      field_simp [hs, hx.ne']
      rw [Real.sq_sqrt hx.le]

theorem scaledBeta_eq {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    scaledBeta x w = Real.sqrt x * b x w := by
  have hx0 : 0 < x := by linarith
  have hv := (variance_pos hx hw).ne'
  unfold scaledBeta b
  rw [projectionNumerator_eq hx0, ← variance_eq hx hw]
  field_simp [hx0.ne', hv]
  rw [Real.sq_sqrt hx0.le]

/-- Complete exact finite formula; all parent logarithms have canceled. -/
theorem ktilde_eq_scaled {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    ktilde x w n = (1 / Real.sqrt x) *
      (grid x w (fun u => 1 / Real.sqrt u) / ((n : ℝ) / x) -
        grid x w (fun u => 1 / u) / Real.sqrt ((n : ℝ) / x) -
        scaledBeta x w * (Real.log ((n : ℝ) / x) - scaledMean x w)) := by
  have hx0 : 0 < x := by linarith
  have hs := (Real.sqrt_pos.mpr hx0).ne'
  rw [ktilde, kW_eq_scaled hx0 hn, ell_eq hx hw hn, scaledBeta_eq hx hw]
  field_simp [hs]

/-- The seven functions in the reviewed grid calculation, in its original order. -/
def gridFunction (i : Fin 7) (u : ℝ) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => Real.log u
  | 2 => (Real.log u)^2
  | 3 => 1 / Real.sqrt u
  | 4 => 1 / u
  | 5 => Real.log u / u
  | _ => Real.log u / Real.sqrt u

def gridDerivative (i : Fin 7) (u : ℝ) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 1 / u
  | 2 => 2 * Real.log u / u
  | 3 => -(1 / (2 * (Real.sqrt u)^3))
  | 4 => -(1 / u^2)
  | 5 => (1 - Real.log u) / u^2
  | _ => (1 - Real.log u / 2) / (u * Real.sqrt u)

theorem gridFunction_hasDerivAt (i : Fin 7) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gridFunction i) (gridDerivative i u) u := by
  have hs := (Real.sqrt_pos.mpr hu).ne'
  have hsq := Real.sq_sqrt hu.le
  fin_cases i
  · simpa [gridFunction, gridDerivative] using hasDerivAt_const u (1 : ℝ)
  · simpa [gridFunction, gridDerivative, one_div] using Real.hasDerivAt_log hu.ne'
  · convert (Real.hasDerivAt_log hu.ne').pow 2 using 1
    simp [gridDerivative]
    ring
  · convert (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_sqrt hu.ne') hs using 1
    simp [gridDerivative]
    field_simp
  · convert (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu.ne' using 1
    simp [gridDerivative]
    ring
  · convert (Real.hasDerivAt_log hu.ne').div (hasDerivAt_id u) hu.ne' using 1
    simp [gridDerivative]
    field_simp
  · convert (Real.hasDerivAt_log hu.ne').div (Real.hasDerivAt_sqrt hu.ne') hs using 1
    simp only [gridDerivative]
    field_simp [hu.ne', hs]
    ring_nf
    rw [hsq]

theorem gridFunction_bound (i : Fin 7) {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 5) :
    |gridFunction i u| ≤ 100 := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hl4 : Real.log u ≤ 4 := (Real.log_le_sub_one_of_pos hu0).trans (by linarith [hu.2])
  have hs1 : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu.1
  have hs0 : 0 < Real.sqrt u := by linarith
  fin_cases i <;> simp only [gridFunction]
  · norm_num
  · rw [abs_of_nonneg hl0]; linarith
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hs0).mpr
    linarith
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hu0).mpr
    linarith [hu.1]
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hu0).mpr
    linarith [hu.1]
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hs0).mpr
    linarith

theorem gridDerivative_bound (i : Fin 7) {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 5) :
    |gridDerivative i u| ≤ 100 := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu2 : 1 ≤ u^2 := by nlinarith [hu.1]
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hl4 : Real.log u ≤ 4 := (Real.log_le_sub_one_of_pos hu0).trans (by linarith [hu.2])
  have hs1 : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu.1
  have hs0 : 0 < Real.sqrt u := by linarith
  have hs3 : 1 ≤ 2 * (Real.sqrt u)^3 := by
    calc
      (1 : ℝ) ≤ 2 * (1 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have hus : 1 ≤ u * Real.sqrt u := by nlinarith [hu.1]
  fin_cases i <;> simp only [gridDerivative]
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hu0).mpr
    linarith [hu.1]
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hu0).mpr
    linarith [hu.1]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (Real.sqrt u)^3)).mpr
    linarith
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (sq_pos_of_pos hu0)).mpr
    linarith
  · rw [abs_div, abs_of_pos (sq_pos_of_pos hu0)]
    apply (div_le_iff₀ (sq_pos_of_pos hu0)).mpr
    have h : |1 - Real.log u| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    linarith
  · rw [abs_div, abs_of_pos (mul_pos hu0 hs0)]
    apply (div_le_iff₀ (mul_pos hu0 hs0)).mpr
    have h : |1 - Real.log u / 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    linarith

theorem gridFunction_continuousOn (i : Fin 7) :
    ContinuousOn (gridFunction i) (Set.Icc (1 : ℝ) 5) := by
  intro u hu
  exact (gridFunction_hasDerivAt i (by linarith [hu.1])).continuousAt.continuousWithinAt

theorem gridFunction_lipschitz (i : Fin 7)
    {u v : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 5) (hv : v ∈ Set.Icc (1 : ℝ) 5) :
    |gridFunction i u - gridFunction i v| ≤ 100 * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gridFunction i) (f' := gridDerivative i) (C := 100)
    (fun z hz => (gridFunction_hasDerivAt i (by linarith [hz.1])).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using gridDerivative_bound i hz)
    (convex_Icc (1 : ℝ) 5) hv hu
  simpa only [Real.norm_eq_abs] using h

/-- Seven unconditional estimates against the genuine integrals, at all admitted parents. -/
theorem seven_grid_integral_errors (i : Fin 7) {x w : ℝ}
    (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |grid x w (gridFunction i) - ∫ u in (1 : ℝ)..w, gridFunction i u| ≤ 600 / x := by
  convert grid_error_of_lipschitz hx hw (M := 100) (K := 100)
    (by norm_num) (by norm_num) (gridFunction_continuousOn i)
    (fun u hu => gridFunction_bound i hu)
    (fun u hu v hv => gridFunction_lipschitz i hu hv) using 1
  norm_num

def gridPrimitive (i : Fin 7) (u : ℝ) : ℝ :=
  match i.val with
  | 0 => u
  | 1 => u * Real.log u - u
  | 2 => u * (Real.log u)^2 - 2 * u * Real.log u + 2 * u
  | 3 => 2 * Real.sqrt u
  | 4 => Real.log u
  | 5 => (Real.log u)^2 / 2
  | _ => 2 * Real.sqrt u * Real.log u - 4 * Real.sqrt u

def gridIntegral (i : Fin 7) (w : ℝ) : ℝ := gridPrimitive i w - gridPrimitive i 1

theorem gridPrimitive_hasDerivAt (i : Fin 7) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gridPrimitive i) (gridFunction i u) u := by
  have hs := (Real.sqrt_pos.mpr hu).ne'
  have hsq := Real.sq_sqrt hu.le
  have hid := hasDerivAt_id u
  have hlog := Real.hasDerivAt_log hu.ne'
  have hsqrt := Real.hasDerivAt_sqrt hu.ne'
  fin_cases i
  · simpa [gridPrimitive, gridFunction] using hid
  · convert (hid.mul hlog).sub hid using 1
    simp [gridFunction]
    field_simp
    ring
  · convert ((hid.mul (hlog.pow 2)).sub ((hid.const_mul 2).mul hlog)).add
      (hid.const_mul 2) using 1
    simp [gridFunction]
    field_simp
    ring
  · convert hsqrt.const_mul 2 using 1
    simp [gridFunction]
    field_simp
  · simpa [gridPrimitive, gridFunction, one_div] using hlog
  · convert (hlog.pow 2).div_const 2 using 1
    simp [gridFunction]
    field_simp
  · convert ((hsqrt.const_mul 2).mul hlog).sub (hsqrt.const_mul 4) using 1
    simp only [gridFunction]
    field_simp [hu.ne', hs]
    ring_nf
    rw [hsq]
    ring

theorem seven_integrals (i : Fin 7) {w : ℝ} (hw : w = 2 ∨ w = 4) :
    (∫ u in (1 : ℝ)..w, gridFunction i u) = gridIntegral i w := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hw5 : w ≤ 5 := by rcases hw with rfl | rfl <;> norm_num
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [Set.uIcc_of_le hw1] at hu
    exact gridPrimitive_hasDerivAt i (by linarith [hu.1])
  · exact ContinuousOn.intervalIntegrable_of_Icc hw1
      ((gridFunction_continuousOn i).mono (by
        intro u hu
        exact ⟨hu.1, hu.2.trans hw5⟩))

theorem seven_grid_errors (i : Fin 7) {x w : ℝ}
    (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |grid x w (gridFunction i) - gridIntegral i w| ≤ 600 / x := by
  rw [← seven_integrals i hw]
  exact seven_grid_integral_errors i hx hw

theorem gridIntegral_abs_le (i : Fin 7) {w : ℝ} (hw : w = 2 ∨ w = 4) :
    |gridIntegral i w| ≤ 300 := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw with rfl | rfl <;> norm_num
  rw [← seven_integrals i hw]
  exact (bounded_integral hw1 le_rfl (by linarith)
    (fun u hu => gridFunction_bound i hu)).trans (by nlinarith)

theorem gridIntegral_zero (w : ℝ) : gridIntegral 0 w = w - 1 := by
  simp [gridIntegral, gridPrimitive]

theorem gridIntegral_three (w : ℝ) : gridIntegral 3 w = A w := by
  simp [gridIntegral, gridPrimitive, A]
  ring

theorem gridIntegral_four (w : ℝ) : gridIntegral 4 w = L w := by
  simp [gridIntegral, gridPrimitive, L]

theorem mean_eq_integrals {w : ℝ} (hw : w = 2 ∨ w = 4) :
    mean w = gridIntegral 1 w / (w - 1) := by
  have hw0 : w - 1 ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  simp only [mean, L, gridIntegral, gridPrimitive, Real.log_one, mul_zero]
  field_simp [hw0]
  ring

theorem V_eq_integrals {w : ℝ} (hw : w = 2 ∨ w = 4) :
    V w = gridIntegral 2 w - (gridIntegral 1 w)^2 / (w - 1) := by
  have hw0 : w - 1 ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  simp only [V, L, gridIntegral, gridPrimitive, Real.log_one, mul_zero,
    sub_zero, one_mul]
  field_simp [hw0]
  ring

theorem B_eq_integrals (w : ℝ) :
    B w = gridIntegral 3 w * gridIntegral 5 w - gridIntegral 4 w * gridIntegral 6 w := by
  simp only [B, L, gridIntegral, gridPrimitive, Real.log_one, Real.sqrt_one,
    mul_zero, sub_zero]
  ring

theorem grid_abs_le (i : Fin 7) {x w : ℝ}
    (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) : |grid x w (gridFunction i)| ≤ 900 := by
  have hx0 : 0 < x := by linarith
  have h600 : 600 / x ≤ (600 : ℝ) := (div_le_iff₀ hx0).mpr (by nlinarith)
  calc
    _ ≤ |grid x w (gridFunction i) - gridIntegral i w| + |gridIntegral i w| :=
      by simpa only [sub_zero] using abs_sub_le (grid x w (gridFunction i)) (gridIntegral i w) 0
    _ ≤ 600 / x + 300 := add_le_add (seven_grid_errors i hx hw) (gridIntegral_abs_le i hw)
    _ ≤ 900 := by linarith

theorem product_error {x a b c d Ea Eb Mb Mc : ℝ} (hx : 0 < x)
    (hEa : 0 ≤ Ea) (_hEb : 0 ≤ Eb) (_hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (ha : |a - c| ≤ Ea / x) (hb : |b - d| ≤ Eb / x)
    (hbm : |b| ≤ Mb) (hcm : |c| ≤ Mc) :
    |a * b - c * d| ≤ (Ea * Mb + Mc * Eb) / x := by
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ (Ea / x) * Mb + Mc * (Eb / x) :=
      add_le_add (mul_le_mul ha hbm (abs_nonneg _) (div_nonneg hEa hx.le))
        (mul_le_mul hcm hb (abs_nonneg _) hMc)
    _ = _ := by ring

/-- Error propagation with independently proved positive denominator floors. -/
theorem ratio_error {x a b c d Ea Eb Mc v z : ℝ} (_hx : 0 < x)
    (hv : 0 < v) (hz : 0 < z) (hvb : v ≤ b) (hzd : z ≤ d)
    (_hEa : 0 ≤ Ea) (_hEb : 0 ≤ Eb) (hMc : 0 ≤ Mc)
    (ha : |a - c| ≤ Ea / x) (hb : |b - d| ≤ Eb / x) (hcm : |c| ≤ Mc) :
    |a / b - c / d| ≤ (Ea / v + Mc * Eb / (v * z)) / x := by
  have hb0 := hv.trans_le hvb
  have hd0 := hz.trans_le hzd
  have hbd : v * z ≤ b * d := mul_le_mul hvb hzd hz.le hb0.le
  calc
    _ = |(a - c) / b + c * (d - b) / (b * d)| := by
      congr 1
      field_simp [hb0.ne', hd0.ne']
      ring
    _ ≤ |(a - c) / b| + |c * (d - b) / (b * d)| := abs_add_le _ _
    _ = |a - c| / b + (|c| * |b - d|) / (b * d) := by
      rw [abs_div, abs_div, abs_mul, abs_sub_comm d b,
        abs_of_pos hb0, abs_of_pos (mul_pos hb0 hd0)]
    _ ≤ (Ea / x) / v + (Mc * (Eb / x)) / (v * z) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_left (abs_nonneg _) hv hvb).trans
          (div_le_div_of_nonneg_right ha hv.le)
      · exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_pos hv hz) hbd).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul hcm hb (abs_nonneg _) hMc) (mul_nonneg hv.le hz.le))
    _ = _ := by ring

theorem scaledMean_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |scaledMean x w - mean w| ≤ 2400 / x := by
  have hw1 : 1 ≤ w - 1 := by rcases hw with rfl | rfl <;> norm_num
  rw [scaledMean, mean_eq_integrals hw]
  have h := ratio_error (by linarith : 0 < x)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
    (grid_one_lower hx hw) hw1
    (by norm_num : (0 : ℝ) ≤ 600) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 300)
    (seven_grid_errors (1 : Fin 7) hx hw) (grid_one_error hx hw)
    (gridIntegral_abs_le (1 : Fin 7) hw)
  norm_num [gridFunction] at h
  exact h

theorem scaledVariance_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |scaledVariance x w - V w| ≤ 2000000 / x := by
  have hx0 : 0 < x := by linarith
  have hw1 : 1 ≤ w - 1 := by rcases hw with rfl | rfl <;> norm_num
  have hsquare : |(grid x w Real.log)^2 - (gridIntegral 1 w)^2| ≤ 720000 / x := by
    have h := product_error hx0
      (by norm_num : (0 : ℝ) ≤ 600) (by norm_num : (0 : ℝ) ≤ 600)
      (by norm_num : (0 : ℝ) ≤ 900) (by norm_num : (0 : ℝ) ≤ 300)
      (seven_grid_errors (1 : Fin 7) hx hw) (seven_grid_errors (1 : Fin 7) hx hw)
      (grid_abs_le (1 : Fin 7) hx hw) (gridIntegral_abs_le (1 : Fin 7) hw)
    norm_num [gridFunction] at h
    simpa only [pow_two] using h
  have hint : |(gridIntegral 1 w)^2| ≤ (90000 : ℝ) := by
    have h := gridIntegral_abs_le (1 : Fin 7) hw
    rw [abs_of_nonneg (sq_nonneg _)]
    have h0 := abs_nonneg (gridIntegral 1 w)
    nlinarith [sq_abs (gridIntegral 1 w)]
  have hrat := ratio_error hx0
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
    (grid_one_lower hx hw) hw1
    (by norm_num : (0 : ℝ) ≤ 720000) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 90000) hsquare (grid_one_error hx hw) hint
  norm_num at hrat
  have hsecond := seven_grid_errors (2 : Fin 7) hx hw
  rw [scaledVariance, V_eq_integrals hw]
  calc
    _ = |(grid x w (fun u => (Real.log u)^2) - gridIntegral 2 w) -
        ((grid x w Real.log)^2 / grid x w (fun _ => 1) -
          (gridIntegral 1 w)^2 / (w - 1))| := by congr 1; ring
    _ ≤ |grid x w (fun u => (Real.log u)^2) - gridIntegral 2 w| +
        |(grid x w Real.log)^2 / grid x w (fun _ => 1) -
          (gridIntegral 1 w)^2 / (w - 1)| := abs_sub _ _
    _ ≤ 600 / x + 1800000 / x := add_le_add hsecond hrat
    _ = 1800600 / x := by ring
    _ ≤ 2000000 / x := div_le_div_of_nonneg_right (by norm_num) hx0.le

theorem scaledNumerator_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |scaledNumerator x w - B w| ≤ 2000000 / x := by
  have hx0 : 0 < x := by linarith
  have hp := product_error hx0
    (by norm_num : (0 : ℝ) ≤ 600) (by norm_num : (0 : ℝ) ≤ 600)
    (by norm_num : (0 : ℝ) ≤ 900) (by norm_num : (0 : ℝ) ≤ 300)
    (seven_grid_errors (3 : Fin 7) hx hw) (seven_grid_errors (5 : Fin 7) hx hw)
    (grid_abs_le (5 : Fin 7) hx hw) (gridIntegral_abs_le (3 : Fin 7) hw)
  have hq := product_error hx0
    (by norm_num : (0 : ℝ) ≤ 600) (by norm_num : (0 : ℝ) ≤ 600)
    (by norm_num : (0 : ℝ) ≤ 900) (by norm_num : (0 : ℝ) ≤ 300)
    (seven_grid_errors (4 : Fin 7) hx hw) (seven_grid_errors (6 : Fin 7) hx hw)
    (grid_abs_le (6 : Fin 7) hx hw) (gridIntegral_abs_le (4 : Fin 7) hw)
  norm_num [gridFunction] at hp hq
  rw [scaledNumerator, B_eq_integrals]
  calc
    _ = |(grid x w (fun u => 1 / Real.sqrt u) * grid x w (fun u => Real.log u / u) -
        gridIntegral 3 w * gridIntegral 5 w) -
        (grid x w (fun u => 1 / u) * grid x w (fun u => Real.log u / Real.sqrt u) -
        gridIntegral 4 w * gridIntegral 6 w)| := by congr 1; ring
    _ ≤ |grid x w (fun u => 1 / Real.sqrt u) * grid x w (fun u => Real.log u / u) -
        gridIntegral 3 w * gridIntegral 5 w| +
        |grid x w (fun u => 1 / u) * grid x w (fun u => Real.log u / Real.sqrt u) -
        gridIntegral 4 w * gridIntegral 6 w| := abs_sub _ _
    _ ≤ 720000 / x + 720000 / x := add_le_add hp hq
    _ = 1440000 / x := by ring
    _ ≤ 2000000 / x := div_le_div_of_nonneg_right (by norm_num) hx0.le

def Cbeta (w : ℝ) : ℝ :=
  2000000 / varianceFloor + |B w| * 2000000 / (varianceFloor * V w)
def Ckappa (w : ℝ) : ℝ := 1200 + Cbeta w * L w + |beta w| * 2400

theorem Cbeta_nonneg {w : ℝ} (hw : w = 2 ∨ w = 4) : 0 ≤ Cbeta w := by
  unfold Cbeta
  exact add_nonneg (div_nonneg (by norm_num) varianceFloor_pos.le)
    (div_nonneg (mul_nonneg (abs_nonneg _) (by norm_num))
      (mul_nonneg varianceFloor_pos.le (V_pos hw).le))

theorem Ckappa_nonneg {w : ℝ} (hw : w = 2 ∨ w = 4) : 0 ≤ Ckappa w := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  unfold Ckappa
  exact add_nonneg (add_nonneg (by norm_num)
    (mul_nonneg (Cbeta_nonneg hw) (Real.log_nonneg hw1)))
    (mul_nonneg (abs_nonneg _) (by norm_num))

theorem scaledBeta_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |scaledBeta x w - beta w| ≤ Cbeta w / x := by
  exact ratio_error (by linarith) varianceFloor_pos (V_pos hw)
    (scaledVariance_lower hx hw) le_rfl (by norm_num) (by norm_num) (abs_nonneg _)
    (scaledNumerator_error hx hw) (scaledVariance_error hx hw) le_rfl

theorem scaledKernel_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    |(grid x w (fun u => 1 / Real.sqrt u) / ((n : ℝ) / x) -
        grid x w (fun u => 1 / u) / Real.sqrt ((n : ℝ) / x) -
        scaledBeta x w * (Real.log ((n : ℝ) / x) - scaledMean x w)) -
      kappa w ((n : ℝ) / x)| ≤ Ckappa w / x := by
  have hx0 : 0 < x := by linarith
  let u : ℝ := (n : ℝ) / x
  have hu := block_ratio_bounds hx0 hn
  have hu0 : 0 < u := by dsimp [u]; linarith [hu.1]
  have hs1 : 1 ≤ Real.sqrt u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu.1
  have hs0 : 0 < Real.sqrt u := by linarith
  have hA : |grid x w (fun u => 1 / Real.sqrt u) - A w| ≤ 600 / x := by
    simpa only [gridFunction, gridIntegral_three] using seven_grid_errors (3 : Fin 7) hx hw
  have hL : |grid x w (fun u => 1 / u) - L w| ≤ 600 / x := by
    simpa only [gridFunction, gridIntegral_four] using seven_grid_errors (4 : Fin 7) hx hw
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlogL : Real.log u ≤ L w := Real.log_le_log hu0 hu.2.le
  have hm := scaledMean_bounds hx hw
  have hell : |Real.log u - scaledMean x w| ≤ L w := by
    rw [abs_le]
    constructor <;> linarith
  have hL0 : 0 ≤ L w := hlog0.trans hlogL
  have h1 : |(grid x w (fun u => 1 / Real.sqrt u) - A w) / u| ≤ 600 / x := by
    rw [abs_div, abs_of_pos hu0]
    calc
      _ ≤ (600 / x) / u := div_le_div_of_nonneg_right hA hu0.le
      _ ≤ (600 / x) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hu.1
      _ = _ := by ring
  have h2 : |(grid x w (fun u => 1 / u) - L w) / Real.sqrt u| ≤ 600 / x := by
    rw [abs_div, abs_of_pos hs0]
    calc
      _ ≤ (600 / x) / Real.sqrt u := div_le_div_of_nonneg_right hL hs0.le
      _ ≤ (600 / x) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hs1
      _ = _ := by ring
  have h3 : |(scaledBeta x w - beta w) * (Real.log u - scaledMean x w)| ≤
      (Cbeta w / x) * L w := by
    rw [abs_mul]
    exact mul_le_mul (scaledBeta_error hx hw) hell (abs_nonneg _)
      (div_nonneg (Cbeta_nonneg hw) hx0.le)
  have h4 : |beta w * (scaledMean x w - mean w)| ≤ |beta w| * (2400 / x) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (scaledMean_error hx hw) (abs_nonneg _)
  change |(grid x w (fun u => 1 / Real.sqrt u) / u -
      grid x w (fun u => 1 / u) / Real.sqrt u -
      scaledBeta x w * (Real.log u - scaledMean x w)) - kappa w u| ≤ _
  calc
    _ = |(grid x w (fun u => 1 / Real.sqrt u) - A w) / u -
        (grid x w (fun u => 1 / u) - L w) / Real.sqrt u -
        (scaledBeta x w - beta w) * (Real.log u - scaledMean x w) +
        beta w * (scaledMean x w - mean w)| := by
      unfold kappa
      congr 1
      ring
    _ ≤ |(grid x w (fun u => 1 / Real.sqrt u) - A w) / u| +
        |(grid x w (fun u => 1 / u) - L w) / Real.sqrt u| +
        |(scaledBeta x w - beta w) * (Real.log u - scaledMean x w)| +
        |beta w * (scaledMean x w - mean w)| := by
      apply (abs_add_le _ _).trans
      apply add_le_add _ le_rfl
      apply (abs_sub _ _).trans
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ 600 / x + 600 / x + (Cbeta w / x) * L w + |beta w| * (2400 / x) :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = Ckappa w / x := by unfold Ckappa; ring

/-- Intended pointwise comparison; no grid or variance supplier remains a premise. -/
theorem pointwise_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    |ktilde x w n - (1 / Real.sqrt x) * kappa w ((n : ℝ) / x)| ≤
      Ckappa w / (x * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  rw [ktilde_eq_scaled hx hw hn, ← mul_sub, abs_mul,
    abs_of_pos (div_pos (by norm_num) hs0)]
  calc
    _ ≤ (1 / Real.sqrt x) * (Ckappa w / x) :=
      mul_le_mul_of_nonneg_left (scaledKernel_error hx hw hn) (by positivity)
    _ = _ := by ring

theorem actual_f_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) : |V282.f n| ≤ 1 + Real.log (4 * x) := by
  have hlog := block_log_nonneg_le hx hw hn
  unfold V282.f
  calc
    _ ≤ |ArithmeticFunction.vonMangoldt n| + |(1 : ℝ)| := abs_sub _ _
    _ = ArithmeticFunction.vonMangoldt n + 1 := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_one]
    _ ≤ Real.log n + 1 := add_le_add ArithmeticFunction.vonMangoldt_le_log le_rfl
    _ ≤ 1 + Real.log (4 * x) := by linarith

/-- The actual compensated-reader error, at every real x ≥ 256 and both widths. -/
theorem actual_reader_error {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |Dtilde x w V282.f - Y x w| ≤
      4 * Ckappa w * (1 + Real.log (4 * x)) / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hC := Ckappa_nonneg hw
  have hlog : 0 ≤ 1 + Real.log (4 * x) := by
    have h := Real.log_nonneg (show 1 ≤ 4 * x by linarith)
    linarith
  have he : Dtilde x w V282.f - Y x w =
      ∑ n ∈ V282.blk x w,
        (ktilde x w n - (1 / Real.sqrt x) * kappa w ((n : ℝ) / x)) * V282.f n := by
    rw [Dtilde, Y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hc : ((V282.blk x w).card : ℝ) ≤ 4 * x := by
    have h := V291.block_card_le_seven_halves (by linarith : 128 ≤ x) hw
    linarith
  rw [he]
  calc
    _ ≤ ∑ n ∈ V282.blk x w,
        |(ktilde x w n - (1 / Real.sqrt x) * kappa w ((n : ℝ) / x)) * V282.f n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ V282.blk x w,
        (Ckappa w / (x * Real.sqrt x)) * (1 + Real.log (4 * x)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul (pointwise_error hx hw hn) (actual_f_abs_le hx hw hn)
        (abs_nonneg _) (div_nonneg hC (mul_nonneg hx0.le hs0.le))
    _ = ((V282.blk x w).card : ℝ) *
        ((Ckappa w / (x * Real.sqrt x)) * (1 + Real.log (4 * x))) := by simp
    _ ≤ (4 * x) * ((Ckappa w / (x * Real.sqrt x)) * (1 + Real.log (4 * x))) :=
      mul_le_mul_of_nonneg_right hc
        (mul_nonneg (div_nonneg hC (mul_nonneg hx0.le hs0.le)) hlog)
    _ = _ := by field_simp [hx0.ne', hs0.ne']

end DesertTargetAudit.V298.Continuum
