import SC1Endpoint
import ProjectedCombined

/-!
V306 Stage C (source candidate; structural transfer only, closes no RH node).

Objects: the V282 block `blk x w = Ico ⌈x⌉₊ ⌈w*x⌉₊`, the actual summand
`V282.f = Λ - 1`, the V298 projected lower-column coefficient
`ℓ_x = Λ * tail_E (E x)` with `E x = ⌊√x⌋₊` fixed at the parent height
(ProjectedDescent:22 object), the V298 arithmetic coefficient `B = Λ * P`,
`g = B - a (log + M3)`, `G`, the moments `hMoment`, `hLogMoment`, the V295
divisor-indicator discrepancy, and the frozen Stage A objects `m, N, Psi, fitted,
Flip, SC1`.

Contents.
* Definitions `ell`, `alpha`, `beta`, `fitSwap`, `fittedL`, `Rsum`, `cell`, `SC1_L`.
* `prefix_combined_abs_le`: for every real `x ≥ 256`, `w ∈ {2, 4}` and every
  integer `t ∈ blk x w`,
  `|∑_{⌈x⌉₊ ≤ n ≤ t} (f n + ℓ_x n - β x - α x log n)| ≤ 40 √x (1 + log (4x))`.
  Chain: `f + ℓ_x = (h_E * B) - 1` pointwise (ProjectedArithmetic:52,
  ProjectedArithmeticPrefix:49); `B = a (log + M3) + g` (:92); divisor-indicator
  prefix discrepancy `≤ 1` on `range` prefixes (FullConvolutionKernel:107), hence
  `≤ 2` on the block by the triangle inequality; log-weighted Abel `≤ 2 log t`
  (FullConvolutionAbel:8); `g`-progression prefix as a `G` difference with
  `|G T| ≤ 10 + 5 log T` (:94, :297); `0 ≤ a ≤ 1` (:223, :227), `0 ≤ M3 ≤ 2`
  (:83, :86); `∑ |h| ≤ E ≤ √x` (ProjectedCombined:388, FullConvolutionSupport:21).
  Each cell costs `≤ 24 + 14 log (4x)`.
* `SC1_L_iff_SC1`: the Stage A sign-clock condition on `f` is equivalent to the
  same condition on `ℓ_x` with the signs `-σ` (head, terminal) and `+σ` (tail), the
  same flip index, the same `X0`, the fit map `fitSwap` and the constant
  `C + 40 (1 + 4^ε/ε)`.

This file supplies no independent arithmetic estimate: `SC1 σ` (equivalently
`SC1_L σ`) remains an OPEN hypothesis.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V306

/-- Projected lower-column coefficient `ℓ_x(n) = (Λ * tail_E (E x)) n`, cutoff fixed at the parent height. -/
def ell (x : ℝ) (n : ℕ) : ℝ := (vonMangoldt * V298.tail_E (V295.E x)) n

/-- Affine log-coefficient `α = a · hMoment (E x)`. -/
def alpha (x : ℝ) : ℝ := V295.a * V298.hMoment (V295.E x)

/-- Affine constant `β = a (M3 · hMoment (E x) - hLogMoment (E x)) - 1`; the `-1` is the real
constant of `V282.f = Λ - 1`. -/
def beta (x : ℝ) : ℝ :=
  V295.a * (V298.M3 * V298.hMoment (V295.E x) - V298.hLogMoment (V295.E x)) - 1

/-- The fit map `(c1, c2) ↦ (β - c1, α - c2)`. -/
def fitSwap (x : ℝ) (c : ℝ × ℝ) : ℝ × ℝ := (beta x - c.1, alpha x - c.2)

/-- `ℓ_x` with one shared affine-in-`log` fit removed (the `L`-side analogue of `fitted`). -/
def fittedL (x c1 c2 : ℝ) (j : ℕ) : ℝ := ell x j - c1 - c2 * Real.log (j : ℝ)

/-- The combined prefix `R(t) = ∑_{⌈x⌉₊ ≤ n ≤ t} (f n + ℓ_x n - β - α log n)`. -/
def Rsum (x : ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ Icc ⌈x⌉₊ t, (V282.f n + ell x n - beta x - alpha x * Real.log (n : ℝ))

/-- Per-divisor cell: block sum of `B (n / d)` over multiples of `d` minus the affine main term. -/
def cell (x : ℝ) (t d : ℕ) : ℝ :=
  ∑ n ∈ Icc ⌈x⌉₊ t, ((if d ∣ n then V298.B (n / d) else 0) -
    (1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ))))

/-- Sign-clock condition on the `L` side: the Stage A `SC1` quantifiers (including
`σ = ±1` and the identical `Flip` witness), with every `Psi (fitted c1 c2)` replaced by
`Psi (fittedL x c1 c2)` and the signs `-σ` (head, terminal), `+σ` (tail). -/
def SC1_L (sigma : ℝ) : Prop :=
  (sigma = 1 ∨ sigma = -1) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
    ∀ x : ℝ, X0 ≤ x →
    ∀ w : ℝ, (w = 2 ∨ w = 4) →
    ∃ k : ℕ, ∃ c1 c2 : ℝ, Flip x w k ∧
      (∀ n ∈ Ico (m x) k,
        (-sigma) * Psi (fittedL x c1 c2) x n ≤ C * x ^ ((1 / 2 : ℝ) + ε)) ∧
      (∀ n ∈ Ico k (N x w),
        sigma * Psi (fittedL x c1 c2) x n ≤ C * x ^ ((1 / 2 : ℝ) + ε)) ∧
      (-sigma) * Psi (fittedL x c1 c2) x (N x w) ≤ C * x ^ ((1 / 2 : ℝ) + ε)

/-! ### Fit map -/

theorem fitSwap_fitSwap (x : ℝ) (c : ℝ × ℝ) : fitSwap x (fitSwap x c) = c := by
  ext <;> simp [fitSwap]

/-! ### Pointwise arithmetic identity -/

/-- `f + ℓ_x = (h_E * B) - 1` pointwise, with the real constant `1`. -/
theorem f_add_ell (x : ℝ) (n : ℕ) :
    V282.f n + ell x n = (V298.h_E (V295.E x) * V298.B) n - 1 := by
  have h1 : (vonMangoldt * V298.P_E (V295.E x)) n =
      vonMangoldt n + (vonMangoldt * V298.tail_E (V295.E x)) n := by
    rw [V298.convolution_split]
    rfl
  have h2 : (vonMangoldt * V298.P_E (V295.E x)) n = (V298.h_E (V295.E x) * V298.B) n := by
    rw [V298.lambda_P_E_eq_h_E_B]
  unfold V282.f ell
  linarith

/-- The truncated convolution at `n ≥ 1` as a sum over the cutoff range. -/
theorem h_E_B_apply {E n : ℕ} (hn : 1 ≤ n) :
    (V298.h_E E * V298.B) n =
      ∑ d ∈ Icc 1 E, if d ∣ n then V295.h d * V298.B (n / d) else 0 := by
  have hs : n.divisors.filter (fun d => d ≤ E) = (Icc 1 E).filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdE⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), hdE⟩, hdn⟩
    · rintro ⟨⟨_, hdE⟩, hdn⟩
      exact ⟨⟨hdn, by omega⟩, hdE⟩
  calc (V298.h_E E * V298.B) n
      = ∑ d ∈ n.divisors, V298.h_E E d * V298.B (n / d) := V295.mul_apply_divisors _ _ n
    _ = ∑ d ∈ n.divisors, if d ≤ E then V295.h d * V298.B (n / d) else 0 := by
        apply Finset.sum_congr rfl
        intro d _
        rw [V298.h_E_apply]
        split_ifs <;> simp
    _ = ∑ d ∈ n.divisors.filter (fun d => d ≤ E), V295.h d * V298.B (n / d) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ d ∈ (Icc 1 E).filter (fun d => d ∣ n), V295.h d * V298.B (n / d) := by rw [hs]
    _ = _ := Finset.sum_filter _ _

/-! ### Divisor-indicator discrepancy on the block -/

theorem ite_sub_div_eq_mul_discrepancy {d n : ℕ} (hn : n ≠ 0) (X : ℝ) :
    (if d ∣ n then X else 0) - (1 / (d : ℝ)) * X = X * V295.discrepancy d n := by
  simp only [V295.discrepancy, if_neg hn]
  split_ifs <;> ring

theorem sum_Icc_eq_sub (F : ℕ → ℝ) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t + 1) :
    ∑ n ∈ Icc m t, F n = ∑ n ∈ Icc 1 t, F n - ∑ n ∈ Icc 1 (m - 1), F n := by
  have h := Finset.sum_Ico_consecutive F hm hmt
  have e1 : Icc m t = Ico m (t + 1) := (Finset.Ico_add_one_right_eq_Icc m t).symm
  have e2 : Icc 1 t = Ico 1 (t + 1) := (Finset.Ico_add_one_right_eq_Icc 1 t).symm
  have e3 : Icc 1 (m - 1) = Ico 1 m := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hm]
  rw [e1, e2, e3]
  linarith

/-- Block discrepancy sum: difference of two `range` prefixes, each `≤ 1`. -/
theorem discrepancy_Icc_abs_le {d : ℕ} (hd : 0 < d) {m t : ℕ} (hmt : m ≤ t + 1) :
    |∑ n ∈ Icc m t, V295.discrepancy d n| ≤ 2 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ hmt]
  have h1 := V295.discrepancy_prefix_abs_le hd (t + 1)
  have h2 := V295.discrepancy_prefix_abs_le hd m
  calc _ ≤ |∑ n ∈ range (t + 1), V295.discrepancy d n| +
        |∑ n ∈ range m, V295.discrepancy d n| := abs_sub _ _
    _ ≤ 2 := by linarith

/-- Log-weighted block discrepancy by finite Abel summation: `≤ 2 log t`. -/
theorem log_discrepancy_Icc_abs_le {d : ℕ} (hd : 0 < d) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    |∑ n ∈ Icc m t, Real.log (n : ℝ) * V295.discrepancy d n| ≤ 2 * Real.log (t : ℝ) := by
  have hlt : m < t + 1 := by omega
  have h := V295.abel_abs_le (fun n : ℕ => Real.log (n : ℝ)) (V295.discrepancy d) hlt
    (fun j _ => V295.discrepancy_prefix_abs_le hd j)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlmt : Real.log (m : ℝ) ≤ Real.log (t : ℝ) :=
    Real.log_le_log hm0 (by exact_mod_cast hmt)
  have hv : (∑ i ∈ Ico m t, |Real.log (i + 1 : ℕ) - Real.log i|) =
      Real.log (t : ℝ) - Real.log (m : ℝ) := by
    have he : ∀ i ∈ Ico m t, |Real.log (i + 1 : ℕ) - Real.log i| =
        Real.log (i + 1 : ℕ) - Real.log i := by
      intro i hi
      apply abs_of_nonneg
      apply sub_nonneg.mpr
      apply Real.log_le_log
      · exact_mod_cast (by have := (mem_Ico.mp hi).1; omega : 0 < i)
      · exact_mod_cast (by omega : i ≤ i + 1)
    rw [Finset.sum_congr rfl he, Finset.sum_Ico_sub (fun i : ℕ => Real.log i) hmt]
  simp only [Nat.add_sub_cancel, Finset.Ico_add_one_right_eq_Icc, one_mul] at h
  rw [hv, abs_of_nonneg (hlm.trans hlmt), abs_of_nonneg hlm] at h
  linarith

/-! ### The `g`-progression as a `G` difference -/

theorem G_natCast (k : ℕ) : V298.G (k : ℝ) = ∑ j ∈ Icc 1 k, V298.g j := by
  simp only [V298.G, Nat.floor_natCast]

/-- Multiples of `d` up to `N`, reindexed by natural division (empty cases included). -/
theorem divisible_prefix (φ : ℕ → ℝ) (d : ℕ) : ∀ N : ℕ,
    (∑ n ∈ Icc 1 N, if d ∣ n then φ (n / d) else 0) = ∑ j ∈ Icc 1 (N / d), φ j := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.succ_div]
    split_ifs with h
    · rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (N / d)) φ]
    · simp

theorem g_progression_Icc {m t d : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t + 1) :
    (∑ n ∈ Icc m t, if d ∣ n then V298.g (n / d) else 0) =
      V298.G ((t / d : ℕ) : ℝ) - V298.G (((m - 1) / d : ℕ) : ℝ) := by
  rw [sum_Icc_eq_sub _ hm hmt, divisible_prefix, divisible_prefix, G_natCast, G_natCast]

/-- `|G k| ≤ 10 + 5 log (4x)` for every natural `k ≤ 4x` (including `k = 0`). -/
theorem G_nat_abs_le {x : ℝ} (hx : 256 ≤ x) {k : ℕ} (hk : (k : ℝ) ≤ 4 * x) :
    |V298.G (k : ℝ)| ≤ 10 + 5 * Real.log (4 * x) := by
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [Nat.cast_zero, V298.G_zero, abs_zero]
    linarith
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    have hlog : Real.log (k : ℝ) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) hk
    have := V298.G_abs_le h1
    linarith

/-! ### Cells -/

/-- Exact cell identity: discrepancy terms plus a `G` difference. -/
theorem cell_eq {x : ℝ} (hx : 256 ≤ x) {t d : ℕ} (hd : 0 < d) (ht : ⌈x⌉₊ ≤ t) :
    cell x t d =
      V295.a * ((∑ n ∈ Icc ⌈x⌉₊ t, Real.log (n : ℝ) * V295.discrepancy d n) +
        (V298.M3 - Real.log (d : ℝ)) * ∑ n ∈ Icc ⌈x⌉₊ t, V295.discrepancy d n) +
      (V298.G ((t / d : ℕ) : ℝ) - V298.G (((⌈x⌉₊ - 1) / d : ℕ) : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hm1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hterm : ∀ n ∈ Icc ⌈x⌉₊ t,
      ((if d ∣ n then V298.B (n / d) else 0) -
        (1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ)))) =
      V295.a * (Real.log (n : ℝ) * V295.discrepancy d n) +
        V295.a * ((V298.M3 - Real.log (d : ℝ)) * V295.discrepancy d n) +
        (if d ∣ n then V298.g (n / d) else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have hdisc := ite_sub_div_eq_mul_discrepancy (d := d) hn0
      (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ))
    by_cases hdn : d ∣ n
    · have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
        rw [Nat.cast_div hdn hdR, Real.log_div hnR hdR]
      simp only [if_pos hdn] at hdisc ⊢
      simp only [V298.g, hlog]
      linear_combination V295.a * hdisc
    · simp only [if_neg hdn] at hdisc ⊢
      linear_combination V295.a * hdisc
  rw [cell, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    g_progression_Icc hm1 (by omega), ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Each cell costs at most `24 + 14 log (4x)`. -/
theorem cell_abs_le {x : ℝ} (hx : 256 ≤ x) {t d : ℕ} (hd : d ∈ Icc 1 (V295.E x))
    (ht : ⌈x⌉₊ ≤ t) (ht4 : (t : ℝ) < 4 * x) :
    |cell x t d| ≤ 24 + 14 * Real.log (4 * x) := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hm1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hlogd := V298.cutoff_log_bounds hx hd
  have hsub : |V298.M3 - Real.log (d : ℝ)| ≤ 2 + Real.log (4 * x) := by
    calc _ ≤ |V298.M3| + |Real.log (d : ℝ)| := abs_sub _ _
      _ = V298.M3 + Real.log (d : ℝ) := by
          rw [abs_of_nonneg V298.M3_nonneg, abs_of_nonneg hlogd.1]
      _ ≤ 2 + Real.log (4 * x) := add_le_add V298.M3_le_two hlogd.2
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (hm1.trans ht)
  have hlogt : Real.log (t : ℝ) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) ht4.le
  have h1 := log_discrepancy_Icc_abs_le hd0 hm1 ht
  have h2 := discrepancy_Icc_abs_le hd0 (by omega : ⌈x⌉₊ ≤ t + 1)
  have hG1 : |V298.G ((t / d : ℕ) : ℝ)| ≤ 10 + 5 * Real.log (4 * x) := by
    apply G_nat_abs_le hx
    calc ((t / d : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.div_le_self t d
      _ ≤ 4 * x := ht4.le
  have hG2 : |V298.G (((⌈x⌉₊ - 1) / d : ℕ) : ℝ)| ≤ 10 + 5 * Real.log (4 * x) := by
    apply G_nat_abs_le hx
    have hc : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    calc (((⌈x⌉₊ - 1) / d : ℕ) : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_le_self _ _
      _ ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ 4 * x := by linarith
  rw [cell_eq hx hd0 ht]
  have ha0 := V298.a_nonneg
  have ha1 := V298.a_le_one
  have hin : |(∑ n ∈ Icc ⌈x⌉₊ t, Real.log (n : ℝ) * V295.discrepancy d n) +
      (V298.M3 - Real.log (d : ℝ)) * ∑ n ∈ Icc ⌈x⌉₊ t, V295.discrepancy d n| ≤
      2 * Real.log (4 * x) + (2 + Real.log (4 * x)) * 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (h1.trans (by linarith))
      (mul_le_mul hsub h2 (abs_nonneg _) (by linarith))
  have hA : |V295.a * ((∑ n ∈ Icc ⌈x⌉₊ t, Real.log (n : ℝ) * V295.discrepancy d n) +
      (V298.M3 - Real.log (d : ℝ)) * ∑ n ∈ Icc ⌈x⌉₊ t, V295.discrepancy d n)| ≤
      2 * Real.log (4 * x) + (2 + Real.log (4 * x)) * 2 := by
    rw [abs_mul, abs_of_nonneg ha0]
    calc _ ≤ 1 * |(∑ n ∈ Icc ⌈x⌉₊ t, Real.log (n : ℝ) * V295.discrepancy d n) +
          (V298.M3 - Real.log (d : ℝ)) * ∑ n ∈ Icc ⌈x⌉₊ t, V295.discrepancy d n| :=
          mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hin
  have hGd := abs_sub (V298.G ((t / d : ℕ) : ℝ)) (V298.G (((⌈x⌉₊ - 1) / d : ℕ) : ℝ))
  calc _ ≤ |V295.a * ((∑ n ∈ Icc ⌈x⌉₊ t, Real.log (n : ℝ) * V295.discrepancy d n) +
          (V298.M3 - Real.log (d : ℝ)) * ∑ n ∈ Icc ⌈x⌉₊ t, V295.discrepancy d n)| +
        |V298.G ((t / d : ℕ) : ℝ) - V298.G (((⌈x⌉₊ - 1) / d : ℕ) : ℝ)| := abs_add_le _ _
    _ ≤ 24 + 14 * Real.log (4 * x) := by linarith

/-! ### The prefix transfer bound -/

/-- The affine main terms are the moment sums of the per-cell affine terms. -/
theorem main_term_eq (E : ℕ) (n : ℕ) :
    V295.a * (V298.M3 * V298.hMoment E - V298.hLogMoment E) +
      V295.a * V298.hMoment E * Real.log (n : ℝ) =
    ∑ d ∈ Icc 1 E, V295.h d *
      ((1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ)))) := by
  have e1 : ∑ d ∈ Icc 1 E, V295.h d *
      ((1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ)))) =
      ∑ d ∈ Icc 1 E, (V295.a * V298.M3 * (V295.h d / (d : ℝ)) -
        V295.a * (V295.h d * Real.log (d : ℝ) / (d : ℝ)) +
        V295.a * Real.log (n : ℝ) * (V295.h d / (d : ℝ))) := by
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  unfold V298.hMoment V298.hLogMoment
  ring

/-- The combined prefix is the `h`-weighted sum of the cells. -/
theorem Rsum_eq_sum_cells {x : ℝ} (hx : 256 ≤ x) (t : ℕ) :
    Rsum x t = ∑ d ∈ Icc 1 (V295.E x), V295.h d * cell x t d := by
  have hx0 : 0 < x := by linarith
  have hm1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hterm : ∀ n ∈ Icc ⌈x⌉₊ t,
      V282.f n + ell x n - beta x - alpha x * Real.log (n : ℝ) =
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * ((if d ∣ n then V298.B (n / d) else 0) -
        (1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ)))) := by
    intro n hn
    have hn1 : 1 ≤ n := hm1.trans (mem_Icc.mp hn).1
    have e2 : ∑ d ∈ Icc 1 (V295.E x), V295.h d * ((if d ∣ n then V298.B (n / d) else 0) -
        (1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ)))) =
        (∑ d ∈ Icc 1 (V295.E x), if d ∣ n then V295.h d * V298.B (n / d) else 0) -
        ∑ d ∈ Icc 1 (V295.E x), V295.h d *
          ((1 / (d : ℝ)) * (V295.a * (Real.log (n : ℝ) + V298.M3 - Real.log (d : ℝ)))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    rw [f_add_ell, h_E_B_apply hn1, e2, ← main_term_eq]
    unfold beta alpha
    ring
  unfold Rsum
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [cell, Finset.mul_sum]

/-- Every integer `t` of the block `blk x w` is below `4x`. -/
theorem blk_lt_four_mul {x w : ℝ} (hw : w = 2 ∨ w = 4) {t : ℕ} (ht : t ∈ V282.blk x w) :
    (t : ℝ) < 4 * x := by
  have h := Nat.lt_ceil.mp (Finset.mem_Ico.mp ht).2
  rcases hw with rfl | rfl <;> linarith

/-- Uniform prefix bound for the combined coefficient `f + ℓ_x` with the affine fit
`(β x, α x)`: every real `x ≥ 256`, both widths, every integer `t` of the block. -/
theorem prefix_combined_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {t : ℕ} (ht : t ∈ V282.blk x w) :
    |∑ n ∈ Finset.Icc ⌈x⌉₊ t,
        (V282.f n + ell x n - beta x - alpha x * Real.log (n : ℝ))| ≤
      40 * Real.sqrt x * (1 + Real.log (4 * x)) := by
  have hx0 : 0 < x := by linarith
  have hmt : ⌈x⌉₊ ≤ t := (Finset.mem_Ico.mp ht).1
  have ht4 : (t : ℝ) < 4 * x := blk_lt_four_mul hw ht
  have hL : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmass : (∑ d ∈ Icc 1 (V295.E x), |V295.h d|) ≤ Real.sqrt x :=
    (V298.h_abs_sum_le _).trans (V295.E_le_sqrt x)
  change |Rsum x t| ≤ _
  rw [Rsum_eq_sum_cells hx t]
  calc _ ≤ ∑ d ∈ Icc 1 (V295.E x), |V295.h d * cell x t d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 (V295.E x), |V295.h d| * (24 + 14 * Real.log (4 * x)) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (cell_abs_le hx hd hmt ht4) (abs_nonneg _)
    _ = (∑ d ∈ Icc 1 (V295.E x), |V295.h d|) * (24 + 14 * Real.log (4 * x)) :=
        (Finset.sum_mul ..).symm
    _ ≤ Real.sqrt x * (24 + 14 * Real.log (4 * x)) :=
        mul_le_mul_of_nonneg_right hmass (by linarith)
    _ ≤ 40 * Real.sqrt x * (1 + Real.log (4 * x)) := by
        nlinarith [mul_nonneg hs.le hL]

/-! ### Transfer between the two sign-clock conditions -/

/-- `L`-fitted prefix with the swapped fit equals the combined prefix minus the `D`-fitted prefix. -/
theorem Psi_fittedL_eq (x c1 c2 : ℝ) (n : ℕ) :
    Psi (fittedL x (beta x - c1) (alpha x - c2)) x n = Rsum x n - Psi (fitted c1 c2) x n := by
  unfold Psi Rsum fittedL fitted m
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The same identity written through `fitSwap`. -/
theorem Psi_fittedL_fitSwap (x c1 c2 : ℝ) (n : ℕ) :
    Psi (fittedL x (fitSwap x (c1, c2)).1 (fitSwap x (c1, c2)).2) x n =
      Rsum x n - Psi (fitted c1 c2) x n :=
  Psi_fittedL_eq x c1 c2 n

/-- `D`-fitted prefix with the swapped fit equals the combined prefix minus the `L`-fitted prefix. -/
theorem Psi_fitted_eq (x c1 c2 : ℝ) (n : ℕ) :
    Psi (fitted (beta x - c1) (alpha x - c2)) x n = Rsum x n - Psi (fittedL x c1 c2) x n := by
  unfold Psi Rsum fittedL fitted m
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem one_add_log_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log (4 * x) ≤ (1 + (4 : ℝ) ^ ε / ε) * x ^ ε := by
  have hx0 : 0 < x := by linarith
  have h4x : 0 < 4 * x := by linarith
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hlog : Real.log (4 * x) ≤ (4 * x) ^ ε / ε := by
    have h1 : Real.log ((4 * x) ^ ε) = ε * Real.log (4 * x) := Real.log_rpow h4x ε
    have h2 : Real.log ((4 * x) ^ ε) ≤ (4 * x) ^ ε - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4x ε)
    rw [le_div_iff₀ hε]
    linarith
  have hmul : (4 * x) ^ ε = (4 : ℝ) ^ ε * x ^ ε := Real.mul_rpow (by norm_num) hx0.le
  rw [hmul] at hlog
  calc 1 + Real.log (4 * x) ≤ x ^ ε + (4 : ℝ) ^ ε * x ^ ε / ε := add_le_add hxe hlog
    _ = (1 + (4 : ℝ) ^ ε / ε) * x ^ ε := by ring

/-- The combined prefix absorbed into `x^(1/2+ε)` at the same height. -/
theorem Rsum_abs_le_rpow {x w ε : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) (hε : 0 < ε)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    |Rsum x n| ≤ 40 * (1 + (4 : ℝ) ^ ε / ε) * x ^ ((1 / 2 : ℝ) + ε) := by
  have hx0 : 0 < x := by linarith
  have h1 : |Rsum x n| ≤ 40 * Real.sqrt x * (1 + Real.log (4 * x)) :=
    prefix_combined_abs_le hx hw hn
  have h2 := one_add_log_le_rpow (by linarith : (1 : ℝ) ≤ x) hε
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hr : x ^ ((1 / 2 : ℝ) + ε) = Real.sqrt x * x ^ ε := by
    rw [Real.rpow_add hx0, Real.sqrt_eq_rpow]
  rw [hr]
  calc |Rsum x n| ≤ 40 * Real.sqrt x * (1 + Real.log (4 * x)) := h1
    _ ≤ 40 * Real.sqrt x * ((1 + (4 : ℝ) ^ ε / ε) * x ^ ε) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 40 * (1 + (4 : ℝ) ^ ε / ε) * (Real.sqrt x * x ^ ε) := by ring

theorem sigma_mul_le_abs {sigma : ℝ} (hs : sigma = 1 ∨ sigma = -1) (r : ℝ) :
    sigma * r ≤ |r| := by
  rcases hs with rfl | rfl
  · simpa using le_abs_self r
  · simpa using neg_le_abs r

theorem neg_sigma_pm {sigma : ℝ} (hs : sigma = 1 ∨ sigma = -1) :
    -sigma = 1 ∨ -sigma = -1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- `SC1 σ → SC1_L σ`: same `X0`, same flip index, fit map `fitSwap`, constant
`C + 40 (1 + 4^ε/ε)`. -/
theorem SC1_L_of_SC1 {sigma : ℝ} (h : SC1 sigma) : SC1_L sigma := by
  refine ⟨h.1, ?_⟩
  intro ε hε
  obtain ⟨C, X0, hC, hX0, hSC⟩ := h.2 ε hε
  have hD : 0 ≤ 40 * (1 + (4 : ℝ) ^ ε / ε) := by positivity
  refine ⟨C + 40 * (1 + (4 : ℝ) ^ ε / ε), X0, by linarith, hX0, ?_⟩
  intro x hx w hw
  have hx256 : 256 ≤ x := hX0.trans hx
  have hwx := wx_pos (by linarith) hw
  obtain ⟨k, c1, c2, hflip, hhead, htail, hterm⟩ := hSC x hx w hw
  have hmk : m x ≤ k := hflip.1.le
  have hkN : k ≤ N x w := hflip.2.1.le
  refine ⟨k, beta x - c1, alpha x - c2, hflip, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hnb : n ∈ V282.blk x w := mem_blk_of_le_le hwx hn1 (by omega)
    have hR := Rsum_abs_le_rpow hx256 hw hε hnb
    have h1 := hhead n hn
    have h2 := sigma_mul_le_abs (neg_sigma_pm h.1) (Rsum x n)
    rw [Psi_fittedL_eq]
    have key : -sigma * (Rsum x n - Psi (fitted c1 c2) x n) =
        sigma * Psi (fitted c1 c2) x n + -sigma * Rsum x n := by ring
    rw [key]
    linarith
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hnb : n ∈ V282.blk x w := mem_blk_of_le_le hwx (hmk.trans hn1) (by omega)
    have hR := Rsum_abs_le_rpow hx256 hw hε hnb
    have h1 := htail n hn
    have h2 := sigma_mul_le_abs h.1 (Rsum x n)
    rw [Psi_fittedL_eq]
    have key : sigma * (Rsum x n - Psi (fitted c1 c2) x n) =
        -sigma * Psi (fitted c1 c2) x n + sigma * Rsum x n := by ring
    rw [key]
    linarith
  · have hnb : N x w ∈ V282.blk x w := mem_blk_of_le_le hwx (hmk.trans hkN) le_rfl
    have hR := Rsum_abs_le_rpow hx256 hw hε hnb
    have h2 := sigma_mul_le_abs (neg_sigma_pm h.1) (Rsum x (N x w))
    rw [Psi_fittedL_eq]
    have key : -sigma * (Rsum x (N x w) - Psi (fitted c1 c2) x (N x w)) =
        sigma * Psi (fitted c1 c2) x (N x w) + -sigma * Rsum x (N x w) := by ring
    rw [key]
    linarith

/-- `SC1_L σ → SC1 σ`: the inverse direction through the same (involutive) fit map. -/
theorem SC1_of_SC1_L {sigma : ℝ} (h : SC1_L sigma) : SC1 sigma := by
  refine ⟨h.1, ?_⟩
  intro ε hε
  obtain ⟨C, X0, hC, hX0, hSC⟩ := h.2 ε hε
  have hD : 0 ≤ 40 * (1 + (4 : ℝ) ^ ε / ε) := by positivity
  refine ⟨C + 40 * (1 + (4 : ℝ) ^ ε / ε), X0, by linarith, hX0, ?_⟩
  intro x hx w hw
  have hx256 : 256 ≤ x := hX0.trans hx
  have hwx := wx_pos (by linarith) hw
  obtain ⟨k, c1, c2, hflip, hhead, htail, hterm⟩ := hSC x hx w hw
  have hmk : m x ≤ k := hflip.1.le
  have hkN : k ≤ N x w := hflip.2.1.le
  refine ⟨k, beta x - c1, alpha x - c2, hflip, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hnb : n ∈ V282.blk x w := mem_blk_of_le_le hwx hn1 (by omega)
    have hR := Rsum_abs_le_rpow hx256 hw hε hnb
    have h1 := hhead n hn
    have h2 := sigma_mul_le_abs h.1 (Rsum x n)
    rw [Psi_fitted_eq]
    have key : sigma * (Rsum x n - Psi (fittedL x c1 c2) x n) =
        -sigma * Psi (fittedL x c1 c2) x n + sigma * Rsum x n := by ring
    rw [key]
    linarith
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hnb : n ∈ V282.blk x w := mem_blk_of_le_le hwx (hmk.trans hn1) (by omega)
    have hR := Rsum_abs_le_rpow hx256 hw hε hnb
    have h1 := htail n hn
    have h2 := sigma_mul_le_abs (neg_sigma_pm h.1) (Rsum x n)
    rw [Psi_fitted_eq]
    have key : -sigma * (Rsum x n - Psi (fittedL x c1 c2) x n) =
        sigma * Psi (fittedL x c1 c2) x n + -sigma * Rsum x n := by ring
    rw [key]
    linarith
  · have hnb : N x w ∈ V282.blk x w := mem_blk_of_le_le hwx (hmk.trans hkN) le_rfl
    have hR := Rsum_abs_le_rpow hx256 hw hε hnb
    have h2 := sigma_mul_le_abs h.1 (Rsum x (N x w))
    rw [Psi_fitted_eq]
    have key : sigma * (Rsum x (N x w) - Psi (fittedL x c1 c2) x (N x w)) =
        -sigma * Psi (fittedL x c1 c2) x (N x w) + sigma * Rsum x (N x w) := by ring
    rw [key]
    linarith

/-- The two sign-clock conditions are equivalent (structural transfer; neither is proved). -/
theorem SC1_L_iff_SC1 (sigma : ℝ) : SC1_L sigma ↔ SC1 sigma :=
  ⟨SC1_of_SC1_L, SC1_L_of_SC1⟩

end DesertTargetAudit.V306
