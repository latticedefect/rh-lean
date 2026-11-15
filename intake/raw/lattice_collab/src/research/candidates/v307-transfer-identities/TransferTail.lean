import ProjectedDescent
import ProjectedArithmeticPrefix

/-!
V307 TransferTail (source candidate; structural identities only).

No estimate is claimed in this file and no RH node moves. Over the pinned
V282/V295/V298 declarations (`V282.blk`, `V295.E`, `V295.Q`, `V295.h`, `V295.P`,
`V298.ktilde`, `V298.lowerColumn`, `V298.B = Λ * P`) it records:

* `conv_reindex`: exact factor-pair reindexing of a weighted Dirichlet
  convolution over any finite set of positive integers (every term retained);
* `P_pos`, `B_one`, `B_pos`: `0 < P n` for `n ≠ 0`, `B 1 = 0`, `0 < B s` for `s ≥ 2`;
* `tailColumn`: the `h`-weighted dilation column `T_s` on the strict tail `d > E x`,
  written `s * d ∈ blk x w` to match `V295.lower_support_bounds`;
* `lowerColumn_sum_eq_neg_tail`: the exact identity
  `Σ_{q ∈ Icc 2 Q} Λ(q) lowerColumn x w q = - Σ_{s ∈ Icc 2 Q} B(s) tailColumn x w s`
  for every real `x > 0` with `1 ≤ E x` and every real width `w`.

`E x = ⌊√x⌋₊` is the V295 parent cutoff; no whole-block cutoff is introduced.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V307

/-- Exact factor-pair reindexing of a weighted Dirichlet convolution over a finite
set `A` of positive integers bounded by `N`: `Σ_{n ∈ A} g(n) (a*f)(n) =
Σ_{s ≤ N} a(s) Σ_{d ≤ N, s d ∈ A} g(s d) f(d)`. Structural; nothing is discarded. -/
theorem conv_reindex (g : ℕ → ℝ) (a f : ArithmeticFunction ℝ) (A : Finset ℕ) (N : ℕ)
    (hA0 : 0 ∉ A) (hAN : ∀ n ∈ A, n ≤ N) :
    ∑ n ∈ A, g n * (a * f) n =
      ∑ s ∈ Icc 1 N, a s * ∑ d ∈ (Icc 1 N).filter (fun d => s * d ∈ A), g (s * d) * f d := by
  have h1 : ∀ n ∈ A, g n * (a * f) n = ∑ s ∈ n.divisors, g n * (a s * f (n / s)) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
    exact Nat.sum_divisorsAntidiagonal (fun s d => g n * (a s * f d))
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun s => A.filter (fun n => s ∣ n)) ?_]
  · apply Finset.sum_congr rfl
    intro s hs
    have hs1 : 0 < s := (Finset.mem_Icc.mp hs).1
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun n => n / s) (fun d => s * d)
    · intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnA, hdvd⟩ := hn
      have hn0 : n ≠ 0 := fun h => hA0 (h ▸ hnA)
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mul_div_cancel' hdvd]
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hs1, ?_⟩, hnA⟩
      exact (Nat.div_le_self n s).trans (hAN n hnA)
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_filter]
      exact ⟨hd.2, dvd_mul_right s d⟩
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro d _
      exact Nat.mul_div_cancel_left d hs1
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]
      ring
  · intro n s
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hnA, hdvd, hn0⟩
      exact ⟨⟨hnA, hdvd⟩, Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans (hAN n hnA)⟩
    · rintro ⟨⟨hnA, hdvd⟩, _, _⟩
      exact ⟨hnA, hdvd, fun h => hA0 (h ▸ hnA)⟩

/-- Pointwise evaluation of a difference of arithmetic functions. -/
theorem af_sub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]

/-- `P n = ∏_{p ∣ n} (1 - p⁻²) > 0` for every `n ≠ 0` (from the pinned prime product). -/
theorem P_pos {n : ℕ} (hn : n ≠ 0) : 0 < V295.P n := by
  rw [V295.P_eq_prime_product hn]
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : 1 / (p : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  linarith

theorem B_one : V298.B 1 = 0 := by
  simp [V298.B, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
    ArithmeticFunction.vonMangoldt_apply_one]

/-- Every transfer weight `B s = (Λ * P)(s)` is strictly positive for `s ≥ 2`:
all terms are nonnegative and the prime divisor supplies a positive one. -/
theorem B_pos {n : ℕ} (hn : 2 ≤ n) : 0 < V298.B n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  rw [V298.B, ArithmeticFunction.mul_apply]
  apply Finset.sum_pos'
  · intro x hx
    have hx2 : x.2 ≠ 0 := by
      intro h
      have hx1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [h, mul_zero] at hx1
      omega
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (P_pos hx2).le
  · refine ⟨(p, n / p), ?_, ?_⟩
    · rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hpn, by omega⟩
    · apply mul_pos
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        exact Real.log_pos (by exact_mod_cast hp.one_lt)
      · exact P_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos).ne'

/-- The `h`-weighted dilation column `T_s(x, w) = Σ_{d > E x, s d ∈ blk x w} h(d) ktilde(s d)`
(the literal V282 block; `s * d` matches `V295.lower_support_bounds`). -/
def tailColumn (x w : ℝ) (s : ℕ) : ℝ :=
  ∑ d ∈ Ico (V295.E x + 1) ⌈w * x⌉₊ with s * d ∈ V282.blk x w,
    V295.h d * V298.ktilde x w (s * d)

/-- `Λ = h * B` since `h * P = 1`. -/
theorem vonMangoldt_eq_h_mul_B : (vonMangoldt : ArithmeticFunction ℝ) = V295.h * V298.B := by
  rw [V298.B, mul_left_comm, V295.h_mul_P, mul_one]

/-- `Λ * tail_E = B * (h_E - h)`: the tail convolution is the `B`-convolution of the
cut-off defect of `h`. -/
theorem vonMangoldt_mul_tail_E (e : ℕ) :
    vonMangoldt * V298.tail_E e = V298.B * (V298.h_E e - V295.h) := by
  unfold V298.tail_E
  linear_combination V298.lambda_P_E_eq_h_E_B e - vonMangoldt_eq_h_mul_B

/-- Exact (CI) transfer identity: the Λ-weighted lower-column sum of
`V298.tail_reindex` equals minus the `B`-weighted sum of the `h`-columns. Holds
for every real `x > 0` with `1 ≤ E x` and every real width `w`. It is an identity
between finite sums; it supplies no estimate. -/
theorem lowerColumn_sum_eq_neg_tail {x w : ℝ} (hx : 0 < x) (hE : 1 ≤ V295.E x) :
    (∑ q ∈ Icc 2 (V295.Q x w), vonMangoldt q * V298.lowerColumn x w q) =
      - ∑ s ∈ Icc 2 (V295.Q x w), V298.B s * tailColumn x w s := by
  set N := ⌈w * x⌉₊ - 1 with hN
  have h0 : 0 ∉ V282.blk x w := by
    intro h
    have hpos := V282.pos_of_mem_blk hx h
    simp at hpos
  have hAN : ∀ n ∈ V282.blk x w, n ≤ N := by
    intro n hn
    have hlt := Nat.lt_ceil.mpr ((V282.mem_blk x w n).mp hn).2
    omega
  rw [← V298.tail_reindex hx hE, vonMangoldt_mul_tail_E, V298.Dtilde,
    conv_reindex (V298.ktilde x w) V298.B (V298.h_E (V295.E x) - V295.h) (V282.blk x w) N h0 hAN]
  have hinner : ∀ s : ℕ,
      (∑ d ∈ (Icc 1 N).filter (fun d => s * d ∈ V282.blk x w),
        V298.ktilde x w (s * d) * (V298.h_E (V295.E x) - V295.h) d) = -tailColumn x w s := by
    intro s
    unfold tailColumn
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset
      (s₁ := (Ico (V295.E x + 1) ⌈w * x⌉₊).filter (fun d => s * d ∈ V282.blk x w)) ?_ ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Ico] at hd
      rw [af_sub_apply, V298.h_E_apply, if_neg (by omega)]
      ring
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨by omega, by omega⟩, hd.2⟩
    · intro d hd hd'
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hd hd'
      have hdE : d ≤ V295.E x := by
        by_contra hcon
        exact hd' ⟨⟨by omega, by omega⟩, hd.2⟩
      rw [af_sub_apply, V298.h_E_apply, if_pos hdE, sub_self, mul_zero]
  simp only [hinner, mul_neg]
  rw [← Finset.sum_neg_distrib]
  have htail_Q : ∀ s, V295.Q x w < s → tailColumn x w s = 0 := by
    intro s hs
    unfold tailColumn
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hd
    exfalso
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · exfalso
        rw [h, zero_mul] at hd
        exact h0 hd.2
      · exact h
    have hb := (V295.lower_support_bounds hs1 (by omega : V295.E x < d) hd.2).2
    omega
  have htail_N : ∀ s, N < s → tailColumn x w s = 0 := by
    intro s hs
    unfold tailColumn
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hd
    exfalso
    have h1 := hAN _ hd.2
    have h2 : s ≤ s * d := Nat.le_mul_of_pos_right s (by omega)
    omega
  have hterm : ∀ s ∈ Icc 1 (max N (V295.Q x w)), s ∉ Icc 1 N →
      -(V298.B s * tailColumn x w s) = 0 := by
    intro s hs hs'
    simp only [Finset.mem_Icc] at hs hs'
    rw [htail_N s (by omega), mul_zero, neg_zero]
  have hterm' : ∀ s ∈ Icc 1 (max N (V295.Q x w)), s ∉ Icc 2 (V295.Q x w) →
      -(V298.B s * tailColumn x w s) = 0 := by
    intro s hs hs'
    simp only [Finset.mem_Icc] at hs hs'
    by_cases h1 : s = 1
    · rw [h1, B_one, zero_mul, neg_zero]
    · rw [htail_Q s (by omega), mul_zero, neg_zero]
  rw [Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_left _ _)) hterm,
    Finset.sum_subset (Finset.Icc_subset_Icc (by norm_num) (le_max_right _ _)) hterm']

end DesertTargetAudit.V307
