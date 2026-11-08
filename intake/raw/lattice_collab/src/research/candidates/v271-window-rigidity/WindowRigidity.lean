import Mathlib

/-!
V271: window rigidity at ratio 6 (Theorem R6).

Source: `lattice-graph/research/novel-V269-window-rigidity-and-duals-2026-11-05/PROOF_R6.md`
(sha256 d36919ff12822a799ca6fe97427ba44b563ca6055e12c9831d27d3931183c947), reviewed in
`REVIEW_R6.md` (sha256 e0d462d96ce3c1ae22db663a2912199bcbc86993af53c45b848e577e31fb3ac9).

For `1 ≤ y0`, `6 * y0 ≤ N` and `g : ℕ → ℝ` with `0 ≤ g n ≤ log n` on `[1, N]` and the
divisor-sum rows `∑_{e ∣ m} g e = log m` on the window `[y0, N]`, `g = Λ` on `[1, N]`.

Proof structure (as in the paper):
* Step 1 (`pow_two_le_log_two`, `pow_two_eq_log_two`): powers of 2, via an odd prime `P`
  from Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) and the row
  `2^A` with `A` minimal such that `y ≤ 2^A`.
* Step 2 (`rows_halve`): one halving step `[y, N] ↦ [⌈y/2⌉, N]`, by inclusion–exclusion
  at 2 and 3 (lower bound) and the 2-adic difference (upper bound).
* Step 3 (`rows_one`, `window_rigidity`): strong downward iteration to the window
  `[1, N]`, then strong induction on `n` against `ArithmeticFunction.vonMangoldt_sum`
  (the Möbius-inversion step).
-/

namespace DesertTargetAudit.V271

open Finset

/-- The divisor-sum rows hold on the window `[y, N]`. -/
def Rows (g : ℕ → ℝ) (N y : ℕ) : Prop :=
  ∀ m, y ≤ m → m ≤ N → Finset.sum (Nat.divisors m) g = Real.log m

/-- Row difference lower bound: for `d ∣ m ≤ N`, every divisor `e` of `m` not dividing `d`
contributes at most the row difference, by nonnegativity of `g` on `[1, N]`. -/
theorem le_rowDiff (g : ℕ → ℝ) (N : ℕ) (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n)
    {m d e : ℕ} (hm0 : m ≠ 0) (hmN : m ≤ N) (hd : d ∣ m) (he : e ∣ m) (hne : ¬ e ∣ d) :
    g e ≤ Finset.sum (Nat.divisors m) g - Finset.sum (Nat.divisors d) g := by
  have hsub : d.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm0 hd
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.single_le_sum (f := g) (fun x hx => ?_) ?_
  · rw [Finset.mem_sdiff, Nat.mem_divisors] at hx
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hm0)
    exact hP x hx0 (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hx.1.1) hmN)
  · rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨he, hm0⟩, fun h => hne h.1⟩

/-- Step 1 prime choice: for `0 < c < y` there is an odd prime `P` with
`y ≤ c * P ≤ 3 * y` (`P = 3` if `y ≤ 3c`, else Bertrand at `⌊y/c⌋ ≥ 3`). -/
theorem exists_odd_prime_window {c y : ℕ} (hc : 0 < c) (hcy : c < y) :
    ∃ P, P.Prime ∧ P ≠ 2 ∧ y ≤ c * P ∧ c * P ≤ 3 * y := by
  by_cases h3 : y ≤ 3 * c
  · exact ⟨3, Nat.prime_three, by norm_num, by linarith, by linarith⟩
  · push_neg at h3
    have hk3 : 3 ≤ y / c := (Nat.le_div_iff_mul_le hc).2 h3.le
    have hdm := Nat.div_add_mod y c
    have hmod := Nat.mod_lt y hc
    generalize y / c = k at hk3 hdm
    generalize y % c = r at hdm hmod
    obtain ⟨P, hPp, hkP, hP2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
    have h1 : c * (k + 1) ≤ c * P := Nat.mul_le_mul_left c hkP
    have h2 : c * P ≤ c * (2 * k) := Nat.mul_le_mul_left c hP2k
    have h1' : c * (k + 1) = c * k + c := by ring
    have h2' : c * (2 * k) = 2 * (c * k) := by ring
    refine ⟨P, hPp, by omega, ?_, ?_⟩
    · omega
    · omega

/-- Step 1, upper bound: `g (2^(j+1)) ≤ log 2` whenever `2^j < y`. -/
theorem pow_two_le_log_two (g : ℕ → ℝ) (N y : ℕ) (hN : 6 * y ≤ N)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hW : Rows g N y) {j : ℕ} (hj : 2 ^ j < y) :
    g (2 ^ (j + 1)) ≤ Real.log 2 := by
  have hc : 0 < 2 ^ j := by positivity
  obtain ⟨P, hPp, hP2, hyP, hP3⟩ := exists_odd_prime_window hc hj
  have hPpos := hPp.pos
  have hcP : 0 < 2 ^ j * P := Nat.mul_pos hc hPpos
  have hm0 : 2 * (2 ^ j * P) ≠ 0 := by omega
  have hmN : 2 * (2 ^ j * P) ≤ N := by omega
  have hdvd : 2 ^ (j + 1) ∣ 2 * (2 ^ j * P) := ⟨P, by ring⟩
  have hndvd : ¬ 2 ^ (j + 1) ∣ 2 ^ j * P := by
    intro h
    rw [pow_succ] at h
    have h2P : 2 ∣ P := (mul_dvd_mul_iff_left hc.ne').1 h
    exact hP2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hPp).1 h2P).symm
  have hle := le_rowDiff g N hP hm0 hmN (dvd_mul_left _ 2) hdvd hndvd
  rw [hW _ (by omega) hmN, hW _ hyP (by omega)] at hle
  have hcP' : ((2 ^ j * P : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hcP.ne'
  rw [Nat.cast_mul (2 : ℕ), Real.log_mul (by norm_num) hcP'] at hle
  norm_num at hle
  linarith

/-- Step 1: `g (2^(a+1)) = log 2` whenever `2^a < y`. -/
theorem pow_two_eq_log_two (g : ℕ → ℝ) (N y : ℕ) (hN : 6 * y ≤ N)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n)
    (hW : Rows g N y) {a : ℕ} (ha : 2 ^ a < y) :
    g (2 ^ (a + 1)) = Real.log 2 := by
  classical
  have hex : ∃ A, y ≤ 2 ^ A := ⟨y, Nat.lt_two_pow_self.le⟩
  obtain ⟨A, hA, hlt⟩ : ∃ A, y ≤ 2 ^ A ∧ ∀ j < A, 2 ^ j < y :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩
  have hy1 : 1 ≤ y := (lt_of_le_of_lt Nat.one_le_two_pow ha).le
  have hAN : 2 ^ A ≤ N := by
    rcases Nat.eq_zero_or_pos A with h0 | hpos
    · rw [h0, pow_zero]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
      have := hlt k (by omega)
      rw [pow_succ]; omega
  have hg1 : g 1 = 0 :=
    le_antisymm (by simpa using hB 1 le_rfl (by omega)) (hP 1 le_rfl (by omega))
  have hrow := hW (2 ^ A) hA hAN
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at hrow
  simp only [Function.Embedding.coeFn_mk] at hrow
  rw [Finset.sum_range_succ', pow_zero, hg1, add_zero, Nat.cast_pow, Real.log_pow] at hrow
  have hsum : ∑ j ∈ range A, (Real.log 2 - g (2 ^ (j + 1))) = 0 := by
    rw [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hnn : ∀ j ∈ range A, 0 ≤ Real.log 2 - g (2 ^ (j + 1)) := fun j hj =>
    sub_nonneg.2 (pow_two_le_log_two g N y hN hP hW (hlt j (Finset.mem_range.1 hj)))
  have haA : a < A := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_lt_of_le ha hA)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum a (Finset.mem_range.2 haA)
  linarith

/-- Step 2: one halving step. The rows on `[y, N]` imply the rows on `[⌈y/2⌉, N]`. -/
theorem rows_halve (g : ℕ → ℝ) (N y : ℕ) (hN : 6 * y ≤ N)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n)
    (hW : Rows g N y) : Rows g N ((y + 1) / 2) := by
  classical
  intro n hn hnN
  by_cases hny : y ≤ n
  · exact hW n hny hnN
  push_neg at hny
  have hn1 : 1 ≤ n := by omega
  have h2n : y ≤ 2 * n := by omega
  have h6n : 6 * n ≤ N := by omega
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  -- Lower bound: inclusion–exclusion at 2 and 3.
  have hlow : Real.log n ≤ Finset.sum (Nat.divisors n) g := by
    have hinter : (2 * n).divisors ∩ (3 * n).divisors = n.divisors := by
      ext e
      simp only [Finset.mem_inter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h2, _⟩, ⟨h3, _⟩⟩
        refine ⟨?_, hn0⟩
        have h3' : e ∣ 2 * n + n := by rwa [show 2 * n + n = 3 * n by ring]
        exact (Nat.dvd_add_right h2).1 h3'
      · rintro ⟨h, _⟩
        exact ⟨⟨Dvd.dvd.mul_left h 2, by omega⟩, ⟨Dvd.dvd.mul_left h 3, by omega⟩⟩
    have hunion := Finset.sum_union_inter (s₁ := (2 * n).divisors) (s₂ := (3 * n).divisors)
      (f := g)
    rw [hinter] at hunion
    have hsub : (2 * n).divisors ∪ (3 * n).divisors ⊆ (6 * n).divisors := by
      apply Finset.union_subset
      · exact Nat.divisors_subset_of_dvd (by omega) ⟨3, by ring⟩
      · exact Nat.divisors_subset_of_dvd (by omega) ⟨2, by ring⟩
    have hle : Finset.sum ((2 * n).divisors ∪ (3 * n).divisors) g ≤
        Finset.sum (6 * n).divisors g := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => ?_)
      rw [Nat.mem_divisors] at hx
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx.1 (by omega)
      exact hP x hx0 (le_trans (Nat.le_of_dvd (by omega) hx.1) h6n)
    rw [hW (2 * n) h2n (by omega), hW (3 * n) (by omega) (by omega)] at hunion
    rw [hW (6 * n) (by omega) h6n] at hle
    have hlog : Real.log ((2 * n : ℕ) : ℝ) + Real.log ((3 * n : ℕ) : ℝ) =
        Real.log ((6 * n : ℕ) : ℝ) + Real.log n := by
      push_cast
      rw [Real.log_mul (by norm_num) hnR, Real.log_mul (by norm_num) hnR,
        Real.log_mul (by norm_num) hnR, show (6 : ℝ) = 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  -- Upper bound: the 2-adic difference.
  have hup : Finset.sum (Nat.divisors n) g ≤ Real.log n := by
    have hdiv : 2 ^ (padicValNat 2 n + 1) ∣ 2 * n := by
      rw [pow_succ, mul_comm]
      exact mul_dvd_mul_left 2 pow_padicValNat_dvd
    have hndiv : ¬ 2 ^ (padicValNat 2 n + 1) ∣ n := pow_succ_padicValNat_not_dvd hn0
    have hle := le_rowDiff g N hP (m := 2 * n) (d := n) (by omega) (by omega)
      (dvd_mul_left n 2) hdiv hndiv
    have ha : 2 ^ padicValNat 2 n < y :=
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) hny
    rw [pow_two_eq_log_two g N y hN hP hB hW ha, hW (2 * n) h2n (by omega)] at hle
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hnR] at hle
    norm_num at hle
    linarith
  exact le_antisymm hup hlow

/-- Step 3: strong downward iteration of the halving step down to the window `[1, N]`. -/
theorem rows_one (g : ℕ → ℝ) (N : ℕ)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n) :
    ∀ y, 1 ≤ y → 6 * y ≤ N → Rows g N y → Rows g N 1 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy hN hW
    rcases eq_or_lt_of_le hy with h | h
    · rw [h]; exact hW
    · exact ih ((y + 1) / 2) (by omega) (by omega) (by omega)
        (rows_halve g N y hN hP hB hW)

/-- **Theorem R6 (window rigidity at ratio 6).** -/
theorem window_rigidity (N y0 : ℕ) (g : ℕ → ℝ) (hy0 : 1 ≤ y0) (hN : 6 * y0 ≤ N)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n)
    (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n)
    (hW : ∀ m, y0 ≤ m → m ≤ N → Finset.sum (Nat.divisors m) g = Real.log m) :
    ∀ n, 1 ≤ n → n ≤ N → g n = ArithmeticFunction.vonMangoldt n := by
  have h1 : Rows g N 1 := rows_one g N hP hB y0 hy0 hN hW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnN
    have hR := h1 n hn hnN
    have hL : ∑ i ∈ n.divisors, ArithmeticFunction.vonMangoldt i = Real.log n :=
      ArithmeticFunction.vonMangoldt_sum
    rw [← Nat.cons_self_properDivisors (by omega), Finset.sum_cons] at hR hL
    have hprop : ∑ i ∈ n.properDivisors, g i =
        ∑ i ∈ n.properDivisors, ArithmeticFunction.vonMangoldt i := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hdn := (Nat.mem_properDivisors.1 hd).2
      exact ih d hdn (Nat.pos_of_mem_properDivisors hd) (by omega)
    linarith

end DesertTargetAudit.V271
