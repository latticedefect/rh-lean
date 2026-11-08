import ProjectedKernel
import ProjectedArithmeticPrefix
import ProjectedDescent

/-! V298 development: the complete projected arithmetic expression. All
progression discrepancies and both global moments remain explicit until the
proved zero moments remove them. This source is not an acceptance record. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V298

/-- Only this auxiliary sequence vanishes at zero; the literal `g` is unchanged. -/
def gPositive (n : ℕ) : ℝ := if n = 0 then 0 else g n

@[simp] theorem gPositive_zero : gPositive 0 = 0 := by simp [gPositive]

theorem gPositive_eq {n : ℕ} (hn : n ≠ 0) : gPositive n = g n := by
  simp [gPositive, hn]

theorem gPositive_range (N : ℕ) :
    (∑ i ∈ range (N + 1), gPositive i) = G N := by
  rw [sum_range_succ_eq_Icc gPositive gPositive_zero]
  simp only [G, Nat.floor_natCast]
  apply Finset.sum_congr rfl
  intro i hi
  exact gPositive_eq (by have := (mem_Icc.mp hi).1; omega)

def progression (x w : ℝ) (d : ℕ) : Finset ℕ :=
  Ico ⌈x / (d : ℝ)⌉₊ ⌈w * x / (d : ℝ)⌉₊

def dilatedProjected (x w : ℝ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ progression x w d, ktilde x w (d * m) * f m

def U (x w : ℝ) (d : ℕ) : ℝ :=
  (∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), ktilde x w n) -
    (1 / (d : ℝ)) * Dtilde x w (fun _ => 1)

def V (x w : ℝ) (d : ℕ) : ℝ :=
  (∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), ktilde x w n * Real.log n) -
    (1 / (d : ℝ)) * Dtilde x w (fun n => Real.log n)

def R (x w : ℝ) (d : ℕ) : ℝ := dilatedProjected x w g d
def hMoment (e : ℕ) : ℝ := ∑ d ∈ Icc 1 e, V295.h d / (d : ℝ)
def hLogMoment (e : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 e, V295.h d * Real.log d / (d : ℝ)

theorem projected_convolution_reindex {x w : ℝ} (hx : 0 < x)
    (f q : ArithmeticFunction ℝ) :
    Dtilde x w (fun n => (f * q) n) =
      ∑ d ∈ Icc 1 ⌈w * x⌉₊, f d * dilatedProjected x w q d := by
  unfold Dtilde dilatedProjected progression
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun z _ => ⟨z.2.1, z.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d, m⟩ hz
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hnA, hdm, hn0⟩ := hz
    have hd0 : d ≠ 0 := by intro hd; subst d; simp at hdm; exact hn0 hdm.symm
    have hdN : d ≤ ⌈w * x⌉₊ := by
      have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨m, hdm.symm⟩
      have hnN := Nat.lt_ceil.mpr ((V282.mem_blk x w n).mp hnA).2
      omega
    have hdmA : d * m ∈ V282.blk x w := by rwa [hdm]
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hdN⟩,
      (V295.dilation_mem (d := d) (Nat.pos_of_ne_zero hd0)).mpr hdmA⟩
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
    have hdmA := (V295.dilation_mem hd0).mp hm
    have hdm0 : d * m ≠ 0 := by exact_mod_cast (V282.pos_of_mem_blk hx hdmA).ne'
    refine ⟨⟨d * m, (d, m)⟩, ?_, rfl⟩
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal]
    exact ⟨hdmA, trivial, hdm0⟩
  · rintro ⟨n, d, m⟩ hz
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    change ktilde x w n * (f d * q m) = f d * (ktilde x w (d * m) * q m)
    rw [← hz.2.1]
    ring

theorem progression_reindex {x w : ℝ} {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ m ∈ progression x w d, f (d * m)) =
      ∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), f n := by
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨(V295.dilation_mem hd).mp hm, dvd_mul_right d m⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    obtain ⟨hnA, m, hdm⟩ := mem_filter.mp hn
    refine ⟨m, ?_, hdm.symm⟩
    exact (V295.dilation_mem hd).mpr (by rwa [← hdm])
  · intro m _
    rfl

theorem dilated_B_exact {x w : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    dilatedProjected x w B d =
      V295.a * ((1 / (d : ℝ)) * Dtilde x w (fun n => Real.log n) + V x w d +
        (M3 - Real.log d) * ((1 / (d : ℝ)) * Dtilde x w (fun _ => 1) + U x w d)) +
      R x w d := by
  have he : ∀ m ∈ progression x w d,
      ktilde x w (d * m) * B m =
        V295.a * (ktilde x w (d * m) * Real.log (d * m : ℕ) +
          (M3 - Real.log d) * ktilde x w (d * m)) + ktilde x w (d * m) * g m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have hp := V282.pos_of_mem_blk hx ((V295.dilation_mem hd).mp hm)
      intro hz
      simp [hz] at hp
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    rw [Nat.cast_mul, Real.log_mul hdR hmR]
    dsimp [g]
    ring
  unfold dilatedProjected
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum,
    progression_reindex hd (fun n => ktilde x w n * Real.log n),
    progression_reindex hd (ktilde x w)]
  dsimp [U, V, R, dilatedProjected]
  ring

theorem projected_discrepancy_identity {x w : ℝ} (hx : 0 < x)
    (d : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ V282.blk x w, f n * V295.discrepancy d n) =
      (∑ n ∈ (V282.blk x w).filter (fun n => d ∣ n), f n) -
        (1 / (d : ℝ)) * ∑ n ∈ V282.blk x w, f n := by
  have he : ∀ n ∈ V282.blk x w, f n * V295.discrepancy d n =
      (if d ∣ n then f n else 0) - (1 / (d : ℝ)) * f n := by
    intro n hn
    have hn0 : n ≠ 0 := by exact_mod_cast (V282.pos_of_mem_blk hx hn).ne'
    simp only [V295.discrepancy, if_neg hn0]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_filter]

theorem U_eq_discrepancy {x w : ℝ} (hx : 0 < x) (d : ℕ) :
    U x w d = ∑ n ∈ V282.blk x w, ktilde x w n * V295.discrepancy d n := by
  rw [projected_discrepancy_identity hx]
  simp [U, Dtilde]

theorem V_eq_discrepancy {x w : ℝ} (hx : 0 < x) (d : ℕ) :
    V x w d = ∑ n ∈ V282.blk x w,
      (ktilde x w n * Real.log n) * V295.discrepancy d n := by
  rw [projected_discrepancy_identity hx]
  rfl

theorem projected_abel_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d l u : ℕ} (hd : 0 < d) (hlu : l < u)
    (hmem : ∀ m ∈ Icc l (u - 1), d * m ∈ V282.blk x w)
    (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ j ≤ u, |∑ i ∈ range j, f i| ≤ K) :
    |∑ m ∈ Ico l u, ktilde x w (d * m) * f m| ≤ K * C0 / Real.sqrt x := by
  have hm : l ∈ Icc l (u - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hn : u - 1 ∈ Icc l (u - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hv := ktilde_variation_le hx hw hd (by omega : l ≤ u - 1) hmem
  have hb := V295.abel_abs_le (fun m => ktilde x w (d * m)) f hlu hF
  have he : |ktilde x w (d * (u - 1))| + |ktilde x w (d * l)| +
      (∑ i ∈ Ico l (u - 1), |ktilde x w (d * (i + 1)) - ktilde x w (d * i)|) ≤
      C0 / Real.sqrt x := by
    have hl := ktilde_abs_le hx hw (hmem l hm)
    have hu := ktilde_abs_le hx hw (hmem (u - 1) hn)
    unfold C0
    rw [add_div, mul_div_assoc]
    linarith
  exact hb.trans ((mul_le_mul_of_nonneg_left he hK).trans_eq (by ring))

theorem projected_log_abel_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d l u : ℕ} (hd : 0 < d) (hlu : l < u)
    (hmem : ∀ m ∈ Icc l (u - 1), d * m ∈ V282.blk x w)
    (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ j ≤ u, |∑ i ∈ range j, f i| ≤ K) :
    |∑ m ∈ Ico l u, (ktilde x w (d * m) * Real.log (d * m : ℕ)) * f m| ≤
      K * (C0 * Real.log (4 * x) + M0 * Real.log 4) / Real.sqrt x := by
  have hm : l ∈ Icc l (u - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hn : u - 1 ∈ Icc l (u - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have he : ∀ m ∈ Icc l (u - 1),
      |ktilde x w (d * m) * Real.log (d * m : ℕ)| ≤ M0 * Real.log (4 * x) / Real.sqrt x := by
    intro m hm
    have hl := block_log_nonneg_le hx hw (hmem m hm)
    rw [abs_mul, abs_of_nonneg hl.1]
    exact (mul_le_mul (ktilde_abs_le hx hw (hmem m hm)) hl.2 hl.1
      (div_nonneg M0_nonneg hs.le)).trans_eq (by ring)
  have hv := ktilde_log_variation_le hx hw hd (by omega : l ≤ u - 1) hmem
  have hb := V295.abel_abs_le
    (fun m => ktilde x w (d * m) * Real.log (d * m : ℕ)) f hlu hF
  have hh : |ktilde x w (d * (u - 1)) * Real.log (d * (u - 1) : ℕ)| +
      |ktilde x w (d * l) * Real.log (d * l : ℕ)| +
      (∑ m ∈ Ico l (u - 1), |ktilde x w (d * (m + 1)) * Real.log (d * (m + 1) : ℕ) -
        ktilde x w (d * m) * Real.log (d * m : ℕ)|) ≤
      (C0 * Real.log (4 * x) + M0 * Real.log 4) / Real.sqrt x := by
    have hl := he l hm
    have hu := he (u - 1) hn
    have hid : (C0 * Real.log (4 * x) + M0 * Real.log 4) / Real.sqrt x =
        2 * (M0 * Real.log (4 * x) / Real.sqrt x) +
          (3 * J0 * Real.log (4 * x) + M0 * Real.log 4) / Real.sqrt x := by
      unfold C0
      ring
    rw [hid]
    linarith
  exact hb.trans ((mul_le_mul_of_nonneg_left hh hK).trans_eq (by ring))

theorem block_ceil_lt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ⌈x⌉₊ < ⌈w * x⌉₊ := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have h2 := Nat.le_ceil (w * x)
  have hwx : 2 * x ≤ w * x := by rcases hw with rfl | rfl <;> nlinarith
  have ht : (⌈x⌉₊ : ℝ) < (⌈w * x⌉₊ : ℝ) := by linarith
  exact_mod_cast ht

theorem block_Icc_mem {x w : ℝ} {m : ℕ}
    (hm : m ∈ Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1)) (hn : 0 < ⌈w * x⌉₊) :
    m ∈ V282.blk x w := by
  rcases mem_Icc.mp hm with ⟨hl, hu⟩
  exact mem_Ico.mpr ⟨hl, by omega⟩

theorem U_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : 0 < d) : |U x w d| ≤ C0 / Real.sqrt x := by
  rw [U_eq_discrepancy (by linarith)]
  have hlt := block_ceil_lt hx hw
  have hm : ∀ m ∈ Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1), 1 * m ∈ V282.blk x w := by
    intro m hm
    simpa using block_Icc_mem hm (by omega)
  have hb := projected_abel_abs_le hx hw (by norm_num : 0 < (1 : ℕ)) hlt hm
    (V295.discrepancy d) (by norm_num : (0 : ℝ) ≤ 1)
    (fun j _ => V295.discrepancy_prefix_abs_le hd j)
  simpa only [one_mul] using hb

theorem V_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : 0 < d) :
    |V x w d| ≤ (C0 * Real.log (4 * x) + M0 * Real.log 4) / Real.sqrt x := by
  rw [V_eq_discrepancy (by linarith)]
  have hlt := block_ceil_lt hx hw
  have hm : ∀ m ∈ Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1), 1 * m ∈ V282.blk x w := by
    intro m hm
    simpa using block_Icc_mem hm (by omega)
  have hb := projected_log_abel_abs_le hx hw (by norm_num : 0 < (1 : ℕ)) hlt hm
    (V295.discrepancy d) (by norm_num : (0 : ℝ) ≤ 1)
    (fun j _ => V295.discrepancy_prefix_abs_le hd j)
  simpa only [one_mul] using hb

theorem gPositive_prefix_bound {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : 0 < d) {j : ℕ} (hj : j ≤ ⌈w * x / (d : ℝ)⌉₊) :
    |∑ i ∈ range j, gPositive i| ≤ 10 + 5 * Real.log (4 * x) := by
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  cases j with
  | zero => simp only [range_zero, sum_empty, abs_zero]; linarith
  | succ N =>
    rw [gPositive_range]
    by_cases hN : N = 0
    · simp [hN, G_zero]; linarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hwx : w * x ≤ 4 * x := by rcases hw with rfl | rfl <;> nlinarith
    have hwx0 : 0 ≤ w * x := by rcases hw with rfl | rfl <;> positivity
    have hNu : (N : ℝ) < w * x / (d : ℝ) := Nat.lt_ceil.mp (by omega)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hdiv : w * x / (d : ℝ) ≤ 4 * x :=
      (div_le_self hwx0 hd1).trans hwx
    have hlog := Real.log_le_log (by linarith : (0 : ℝ) < N) (hNu.le.trans hdiv)
    exact (G_abs_le hN1).trans (by linarith)

theorem R_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : 0 < d) :
    |R x w d| ≤ C0 * (10 + 5 * Real.log (4 * x)) / Real.sqrt x := by
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ 10 + 5 * Real.log (4 * x) := by linarith
  have he : R x w d = ∑ m ∈ progression x w d,
      ktilde x w (d * m) * gPositive m := by
    unfold R dilatedProjected
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by
      have hp := V282.pos_of_mem_blk (by linarith : 0 < x) ((V295.dilation_mem hd).mp hm)
      intro hz
      simp [hz] at hp
    rw [gPositive_eq hm0]
  rw [he]
  unfold progression
  by_cases hlt : ⌈x / (d : ℝ)⌉₊ < ⌈w * x / (d : ℝ)⌉₊
  · have hm : ∀ m ∈ Icc ⌈x / (d : ℝ)⌉₊ (⌈w * x / (d : ℝ)⌉₊ - 1),
        d * m ∈ V282.blk x w := by
      intro m hm
      rcases mem_Icc.mp hm with ⟨hl, hu⟩
      exact (V295.dilation_mem hd).mp (mem_Ico.mpr ⟨hl, by omega⟩)
    exact (projected_abel_abs_le hx hw hd hlt hm gPositive hK
      (fun j hj => gPositive_prefix_bound hx hw hd hj)).trans_eq (by ring)
  · rw [Ico_eq_empty_of_le (by omega), sum_empty, abs_zero]
    exact div_nonneg (mul_nonneg C0_nonneg hK) (Real.sqrt_nonneg x)

theorem cutoff_le_upper {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    V295.E x ≤ ⌈w * x⌉₊ := by
  have he := V295.E_le_sqrt x
  have hs := V295.four_sqrt_lt_parent hx
  have hs0 := Real.sqrt_nonneg x
  have hu := Nat.le_ceil (w * x)
  have hwx : x ≤ w * x := by rcases hw with rfl | rfl <;> nlinarith
  have hr : (V295.E x : ℝ) ≤ (⌈w * x⌉₊ : ℝ) := by linarith
  exact_mod_cast hr

theorem fullWeighted_reindex {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    fullWeighted x w = ∑ d ∈ Icc 1 (V295.E x), V295.h d * dilatedProjected x w B d := by
  rw [fullWeighted, lambda_P_E_eq_h_E_B, projected_convolution_reindex (by linarith)]
  calc
    _ = ∑ d ∈ Icc 1 (V295.E x), h_E (V295.E x) d * dilatedProjected x w B d := by
      symm
      apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (cutoff_le_upper hx hw))
      intro d hd hdE
      have hd1 := (mem_Icc.mp hd).1
      have hde : ¬ d ≤ V295.E x := by simpa only [mem_Icc, hd1, true_and] using hdE
      simp [h_E_apply, hde]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [h_E_apply, if_pos (mem_Icc.mp hd).2]

/-- Complete finite formula: neither mean nor progression defect is silently removed. -/
theorem fullWeighted_finite_identity {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    fullWeighted x w =
      V295.a * hMoment (V295.E x) * Dtilde x w (fun n => Real.log n) +
      V295.a * (M3 * hMoment (V295.E x) - hLogMoment (V295.E x)) *
        Dtilde x w (fun _ => 1) +
      V295.a * (∑ d ∈ Icc 1 (V295.E x), V295.h d *
        (V x w d + (M3 - Real.log d) * U x w d)) +
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * R x w d := by
  rw [fullWeighted_reindex hx hw]
  have he : ∀ d ∈ Icc 1 (V295.E x), V295.h d * dilatedProjected x w B d =
      V295.a * (V295.h d / (d : ℝ)) * Dtilde x w (fun n => Real.log n) +
      (V295.a * M3) * (V295.h d / (d : ℝ)) * Dtilde x w (fun _ => 1) -
      V295.a * (V295.h d * Real.log d / (d : ℝ)) * Dtilde x w (fun _ => 1) +
      V295.a * (V295.h d * (V x w d + (M3 - Real.log d) * U x w d)) +
      V295.h d * R x w d := by
    intro d hd
    rw [dilated_B_exact (by linarith) (mem_Icc.mp hd).1]
    ring
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  dsimp [hMoment, hLogMoment]
  ring

theorem fullWeighted_centered_identity {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    fullWeighted x w = V295.a * (∑ d ∈ Icc 1 (V295.E x), V295.h d *
      (V x w d + (M3 - Real.log d) * U x w d)) +
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * R x w d := by
  rw [fullWeighted_finite_identity hx hw, Dtilde_const w 1 (by linarith)]
  have hz : Dtilde x w (fun n => Real.log n) = 0 := ktilde_log_moment hx hw
  rw [hz]
  ring

theorem gPositive_range_pred {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range N, gPositive i) = G (N - 1 : ℕ) := by
  have he : N - 1 + 1 = N := by omega
  simpa only [he] using gPositive_range (N - 1)

/-- The literal two Abel endpoint terms and every interior prefix are retained. -/
theorem R_abel_exact {x w : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (hlt : ⌈x / (d : ℝ)⌉₊ < ⌈w * x / (d : ℝ)⌉₊) :
    R x w d =
      ktilde x w (d * (⌈w * x / (d : ℝ)⌉₊ - 1)) * G (⌈w * x / (d : ℝ)⌉₊ - 1 : ℕ) -
      ktilde x w (d * ⌈x / (d : ℝ)⌉₊) * G (⌈x / (d : ℝ)⌉₊ - 1 : ℕ) -
      ∑ m ∈ Ico ⌈x / (d : ℝ)⌉₊ (⌈w * x / (d : ℝ)⌉₊ - 1),
        (ktilde x w (d * (m + 1)) - ktilde x w (d * m)) * G m := by
  have hl : 0 < ⌈x / (d : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : R x w d = ∑ m ∈ Ico ⌈x / (d : ℝ)⌉₊ ⌈w * x / (d : ℝ)⌉₊,
      ktilde x w (d * m) * gPositive m := by
    unfold R dilatedProjected progression
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Ico.mp hm).1; omega
    rw [gPositive_eq hm0]
  have hid := Finset.sum_Ico_by_parts (fun m => ktilde x w (d * m)) gPositive hlt
  simp only [smul_eq_mul] at hid
  rw [he, hid]
  simp only [gPositive_range,
    gPositive_range_pred hl, gPositive_range_pred (by omega : 0 < ⌈w * x / (d : ℝ)⌉₊)]

theorem h_abs_sum_le (e : ℕ) : (∑ d ∈ Icc 1 e, |V295.h d|) ≤ e := by
  calc
    _ ≤ ∑ _d ∈ Icc 1 e, (1 : ℝ) :=
      Finset.sum_le_sum (fun d _ => V295.h_abs_le_one d)
    _ = e := by simp

theorem cutoff_log_bounds {x : ℝ} (hx : 256 ≤ x) {d : ℕ}
    (hd : d ∈ Icc 1 (V295.E x)) :
    0 ≤ Real.log d ∧ Real.log d ≤ Real.log (4 * x) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have hde : (d : ℝ) ≤ V295.E x := by exact_mod_cast (mem_Icc.mp hd).2
  have he := V295.E_le_sqrt x
  have hs := V295.four_sqrt_lt_parent hx
  have hs0 := Real.sqrt_nonneg x
  exact ⟨Real.log_nonneg hd1, Real.log_le_log (by linarith) (by linarith)⟩

theorem combined_cell_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {d : ℕ} (hd : d ∈ Icc 1 (V295.E x)) :
    |V295.a * (V x w d + (M3 - Real.log d) * U x w d) + R x w d| ≤
      (C0 * (12 + 7 * Real.log (4 * x)) + M0 * Real.log 4) / Real.sqrt x := by
  let L := Real.log (4 * x)
  let S := Real.sqrt x
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hC := C0_nonneg
  have hM := M0_nonneg
  have hlog4 := log_four_nonneg
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hlog := cutoff_log_bounds hx hd
  have hsub : |M3 - Real.log d| ≤ 2 + L := by
    calc
      _ ≤ |M3| + |Real.log d| := abs_sub _ _
      _ = M3 + Real.log d := by rw [abs_of_nonneg M3_nonneg, abs_of_nonneg hlog.1]
      _ ≤ 2 + L := add_le_add M3_le_two hlog.2
  have hU := U_abs_le hx hw hd0
  have hV := V_abs_le hx hw hd0
  have hR := R_abs_le hx hw hd0
  have hinside : |V x w d + (M3 - Real.log d) * U x w d| ≤
      (C0 * L + M0 * Real.log 4) / S + (2 + L) * (C0 / S) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hV (mul_le_mul hsub hU (abs_nonneg _) (by linarith))
  have hpos : 0 ≤ (C0 * L + M0 * Real.log 4) / S + (2 + L) * (C0 / S) := by
    positivity
  calc
    _ ≤ |V295.a * (V x w d + (M3 - Real.log d) * U x w d)| + |R x w d| := abs_add_le _ _
    _ = V295.a * |V x w d + (M3 - Real.log d) * U x w d| + |R x w d| := by
      rw [abs_mul, abs_of_nonneg a_nonneg]
    _ ≤ V295.a * ((C0 * L + M0 * Real.log 4) / S + (2 + L) * (C0 / S)) +
        C0 * (10 + 5 * L) / S := add_le_add
      (mul_le_mul_of_nonneg_left hinside a_nonneg) hR
    _ ≤ ((C0 * L + M0 * Real.log 4) / S + (2 + L) * (C0 / S)) +
        C0 * (10 + 5 * L) / S := add_le_add
      ((mul_le_mul_of_nonneg_right a_le_one hpos).trans_eq (one_mul _)) le_rfl
    _ = _ := by dsimp [L, S]; ring

/-- The complete weighted expression is bounded; neither signed summand is isolated. -/
theorem fullWeighted_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |fullWeighted x w| ≤ 13 * C0 * (1 + Real.log (4 * x)) := by
  let A := C0 * (12 + 7 * Real.log (4 * x)) + M0 * Real.log 4
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hC := C0_nonneg
  have hM := M0_nonneg
  have hlog4 := log_four_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have he : fullWeighted x w = ∑ d ∈ Icc 1 (V295.E x), V295.h d *
      (V295.a * (V x w d + (M3 - Real.log d) * U x w d) + R x w d) := by
    rw [fullWeighted_centered_identity hx hw, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hmass : (∑ d ∈ Icc 1 (V295.E x), |V295.h d|) ≤ Real.sqrt x :=
    (h_abs_sum_le _).trans (V295.E_le_sqrt x)
  calc
    _ = |∑ d ∈ Icc 1 (V295.E x), V295.h d *
        (V295.a * (V x w d + (M3 - Real.log d) * U x w d) + R x w d)| := by rw [he]
    _ ≤ ∑ d ∈ Icc 1 (V295.E x), |V295.h d *
        (V295.a * (V x w d + (M3 - Real.log d) * U x w d) + R x w d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 (V295.E x), |V295.h d| * (A / Real.sqrt x) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (combined_cell_abs_le hx hw hd) (abs_nonneg _)
    _ = (∑ d ∈ Icc 1 (V295.E x), |V295.h d|) * (A / Real.sqrt x) := (Finset.sum_mul ..).symm
    _ ≤ Real.sqrt x * (A / Real.sqrt x) :=
      mul_le_mul_of_nonneg_right hmass (div_nonneg hA hs.le)
    _ = A := by field_simp
    _ ≤ 13 * C0 * (1 + Real.log (4 * x)) := by
      have hmc : M0 * Real.log 4 ≤ C0 :=
        (mul_le_mul_of_nonneg_left log_four_le_two hM).trans (by nlinarith [twoM0_le_C0])
      dsimp [A]
      nlinarith [mul_nonneg hC hL]

theorem combined_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |Dtilde x w V282.f + ∑ q ∈ Icc 2 (V295.Q x w), vonMangoldt q * lowerColumn x w q| ≤
      13 * C0 * (1 + Real.log (4 * x)) := by
  rw [exact_descent_centered w hx]
  exact fullWeighted_abs_le hx hw

end DesertTargetAudit.V298
