import Mathlib

/-!
# V282: window-LP findings of V278/V279 (structural, Mathlib only)

Sources: `lattice-graph/research/novel-V279-anchor-rigidity-2026-11-05/PACKET.md`
(Lemma Z §4, Link to E2-a as superseded by REVIEW_C2 item 2 in §7) and
`lattice-graph/research/novel-V278-explicit-fakes-vs-localization-2026-11-05/PACKET.md`
(O1–O4 §1, E2-a/b/c §4, O6 as corrected in §6). Task packet:
`lattice-graph/research/novel-V282-window-lp-findings-lean-2026-11-05/PACKET.json` with
`AMENDMENT_1.md`.

Objects: the window LP constraints in V271 form on `g : ℕ → ℝ`,
(P) `∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n`, (B) `∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n`,
(W) `∀ m, y0 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m`, with
`Λ = ArithmeticFunction.vonMangoldt`; at `ρ = 4`, `y0 = (N + 3) / 4`. V265's `f`, `blk` and
`detBlk` are copied verbatim; `CoverFeasible` is copied verbatim from the V281 packet.

All results are structural/restatement results: no bound on `P_I`, no S/I edge;
`TwoWidthBound` stays open.
-/

open Finset

namespace DesertTargetAudit.V282

/-! ### Definitions -/

/-- V281's single-anchor cover problem `S(a, b)`, verbatim. -/
def CoverFeasible (a b : ℕ) : Prop := ∃ c : ℕ → ℝ, (∀ i, 2 ≤ i → i ≤ b → 0 ≤ c i) ∧ ∀ j, a ≤ j → j ≤ b → ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), c i = 1

/-- V265's `f`, verbatim. -/
noncomputable def f (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ) - 1

/-- V265's block, verbatim. -/
noncomputable def blk (x w : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊

/-- V265's determinant, verbatim. -/
noncomputable def detBlk (x w : ℝ) : ℝ :=
  (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x w, f n / n) -
    (∑ n ∈ blk x w, (1 : ℝ) / n) * (∑ n ∈ blk x w, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)))

/-- The kernel `k_I(a) = (h_I − √a H_I)/a` of V278 §0. -/
noncomputable def kW (x w : ℝ) (a : ℕ) : ℝ := ((∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) - Real.sqrt a * (∑ n ∈ blk x w, (1 : ℝ) / n)) / a

/-- `Δ_I(g) = Σ_{a ∈ I} k_I(a) g(a)`. -/
noncomputable def deltaW (x w : ℝ) (g : ℕ → ℝ) : ℝ := ∑ a ∈ blk x w, kW x w a * g a

/-- The V275 noncoprime pair sum `p_B(g)`. -/
noncomputable def pB (B : Finset ℕ) (g : ℕ → ℝ) : ℝ := ∑ q ∈ (B ×ˢ B).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2), |g q.1 - g q.2| * ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2))

/-! ### Blocks (V265 / V275 statements and proofs) -/

theorem mem_blk (x w : ℝ) (n : ℕ) : n ∈ blk x w ↔ x ≤ n ∧ (n : ℝ) < w * x := by
  simp only [blk, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

lemma pos_of_mem_blk {x w : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ blk x w) : (0 : ℝ) < n :=
  lt_of_lt_of_le hx ((mem_blk x w n).1 hn).1

/-! ### Divisor sums -/

/-- Splitting off the divisor `1`. -/
theorem sum_divisors_split (j : ℕ) (hj : j ≠ 0) (ψ : ℕ → ℝ) :
    ∑ i ∈ Nat.divisors j, ψ i = ψ 1 + ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), ψ i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.divisors j) (fun i => 2 ≤ i)]
  have h : (Nat.divisors j).filter (fun i => ¬ 2 ≤ i) = {1} := by
    ext i
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi, -⟩, h2⟩
      have := Nat.pos_of_dvd_of_pos hi (Nat.pos_of_ne_zero hj)
      omega
    · rintro rfl
      exact ⟨⟨one_dvd j, hj⟩, by omega⟩
  rw [h, Finset.sum_singleton, add_comm]

/-- Every `i ∈ [1, b]` has a multiple in `[a, b]` when `b ≥ 2a − 1`. -/
theorem exists_multiple (a b i : ℕ) (hb : 2 * a - 1 ≤ b) (hi : 1 ≤ i) (hib : i ≤ b) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ i ∣ j := by
  by_cases hia : a ≤ i
  · exact ⟨i, hia, hib, dvd_refl i⟩
  · push_neg at hia
    have h1 := Nat.div_add_mod (a + i - 1) i
    have h2 := Nat.mod_lt (a + i - 1) (show 0 < i by omega)
    refine ⟨i * ((a + i - 1) / i), ?_, ?_, dvd_mul_right i _⟩
    · generalize i * ((a + i - 1) / i) = P at h1 ⊢
      generalize (a + i - 1) % i = r at h1 h2
      omega
    · generalize i * ((a + i - 1) / i) = P at h1 ⊢
      generalize (a + i - 1) % i = r at h1 h2
      omega

/-! ### Lemma Z (V279 §4) -/

/-- The rows give `ψ 1 + (nonnegative filtered sum) = 0`. -/
theorem row_filter (a b : ℕ) (ψ : ℕ → ℝ) (ha : 1 ≤ a)
    (hpos : ∀ i, 2 ≤ i → i ≤ b → 0 ≤ ψ i)
    (hrow : ∀ j, a ≤ j → j ≤ b → ∑ i ∈ Nat.divisors j, ψ i = 0)
    (j : ℕ) (hja : a ≤ j) (hjb : j ≤ b) :
    ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), ψ i = -ψ 1 ∧
      ∀ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), 0 ≤ ψ i := by
  have hj : j ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · have := hrow j hja hjb
    rw [sum_divisors_split j hj ψ] at this
    linarith
  · intro i hi
    rw [Finset.mem_filter, Nat.mem_divisors] at hi
    exact hpos i hi.2 (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hi.1.1) hjb)

/-- The explicit cover of Lemma Z (ii): `c i = ψ i / (−ψ 1)`. -/
theorem cover_witness (a b : ℕ) (ψ : ℕ → ℝ) (ha : 1 ≤ a)
    (hpos : ∀ i, 2 ≤ i → i ≤ b → 0 ≤ ψ i)
    (hrow : ∀ j, a ≤ j → j ≤ b → ∑ i ∈ Nat.divisors j, ψ i = 0) (hneg : ψ 1 < 0) :
    (∀ i, 2 ≤ i → i ≤ b → 0 ≤ ψ i / (-ψ 1)) ∧
      ∀ j, a ≤ j → j ≤ b → ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), ψ i / (-ψ 1) = 1 := by
  have hn : 0 < -ψ 1 := by linarith
  refine ⟨fun i hi hib => div_nonneg (hpos i hi hib) hn.le, fun j hja hjb => ?_⟩
  rw [← Finset.sum_div, (row_filter a b ψ ha hpos hrow j hja hjb).1, div_self hn.ne']

/-- **Lemma Z** (V279 §4). -/
theorem lemma_Z (a b : ℕ) (ψ : ℕ → ℝ) (ha : 2 ≤ a) (hb : 2 * a - 1 ≤ b) (hpos : ∀ i, 2 ≤ i → i ≤ b → 0 ≤ ψ i) (hrow : ∀ j, a ≤ j → j ≤ b → ∑ i ∈ Nat.divisors j, ψ i = 0) : ψ 1 ≤ 0 ∧ (ψ 1 = 0 → ∀ i, 1 ≤ i → i ≤ b → ψ i = 0) ∧ (ψ 1 < 0 → CoverFeasible a b) := by
  have ha1 : 1 ≤ a := by omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := row_filter a b ψ ha1 hpos hrow a le_rfl (by omega)
    have := Finset.sum_nonneg h2
    linarith
  · intro h0 i hi hib
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h]; exact h0
    · obtain ⟨j, hja, hjb, hij⟩ := exists_multiple a b i hb hi hib
      obtain ⟨h1, h2⟩ := row_filter a b ψ ha1 hpos hrow j hja hjb
      rw [h0, neg_zero] at h1
      have hmem : i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i) := by
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hij, by omega⟩, h⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 i hmem
  · intro hneg
    exact ⟨fun i => ψ i / (-ψ 1), cover_witness a b ψ ha1 hpos hrow hneg⟩

/-! ### E2-a: the single-anchor reduction -/

/-- The divisors of `q * j` divisible by `q` are `q * i`, `i ∣ j`. -/
theorem filter_dvd_divisors (q j : ℕ) (hq : 0 < q) (hj : j ≠ 0) :
    (Nat.divisors (q * j)).filter (fun e => q ∣ e) = (Nat.divisors j).image (fun i => q * i) := by
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨he, -⟩, i, rfl⟩
    exact ⟨i, ⟨(Nat.mul_dvd_mul_iff_left hq).1 he, hj⟩, rfl⟩
  · rintro ⟨i, ⟨hi, -⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left q hi, mul_ne_zero hq.ne' hj⟩, dvd_mul_right q i⟩

/-- A row residual is the sum of `g − Λ` over the divisors divisible by `q`. -/
theorem row_residual (N q : ℕ) (g : ℕ → ℝ)
    (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ e ∈ Nat.divisors m, g e - Real.log m =
      ∑ e ∈ (Nat.divisors m).filter (fun e => q ∣ e),
        (g e - ArithmeticFunction.vonMangoldt e) := by
  rw [← ArithmeticFunction.vonMangoldt_sum (n := m), ← Finset.sum_sub_distrib]
  refine (Finset.sum_filter_of_ne fun e he hne => ?_).symm
  by_contra hqe
  rw [Nat.mem_divisors] at he
  have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1 (by omega)
  have heN : e ≤ N := le_trans (Nat.le_of_dvd (by omega) he.1) hmN
  exact hne (by rw [hsupp e he1 heN hqe, sub_self])

/-- The residual on a multiple `q * j` is the anchor-row sum at `j`. -/
theorem row_residual_mul (N q : ℕ) (g : ℕ → ℝ) (hq : 0 < q)
    (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n)
    (j : ℕ) (hj : j ≠ 0) (hjN : q * j ≤ N) :
    ∑ e ∈ Nat.divisors (q * j), g e - Real.log (q * j : ℕ) =
      ∑ i ∈ Nat.divisors j, (g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) := by
  rw [row_residual N q g hsupp (q * j) (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hq.ne' hj)) hjN,
    filter_dvd_divisors q j hq hj,
    Finset.sum_image (fun i _ k _ h => Nat.eq_of_mul_eq_mul_left hq h)]

/-- **E2-a (single-anchor reduction).** -/
theorem anchor_reduction (N y0 q : ℕ) (g : ℕ → ℝ) (hq : q.Prime)
    (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n) :
    (∀ m, y0 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m) ↔
      ∀ j, (y0 + q - 1) / q ≤ j → j ≤ N / q →
        ∑ i ∈ Nat.divisors j, (g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) = 0 := by
  have hq0 : 0 < q := hq.pos
  constructor
  · intro hW j hj1 hj2
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · rw [h0, Nat.divisors_zero, Finset.sum_empty]
    · have hlo : y0 + q - 1 < (j + 1) * q := (Nat.div_lt_iff_lt_mul hq0).1 (by omega)
      have hhi : j * q ≤ N := (Nat.le_div_iff_mul_le hq0).1 hj2
      have hm1 : y0 ≤ q * j := by
        rw [Nat.add_mul, one_mul] at hlo
        rw [mul_comm]
        omega
      have hm2 : q * j ≤ N := by rw [mul_comm]; exact hhi
      rw [← row_residual_mul N q g hq0 hsupp j hjpos.ne' hm2, hW (q * j) hm1 hm2, sub_self]
  · intro hR m hm1 hm2
    rcases Nat.eq_zero_or_pos m with h0 | hmpos
    · rw [h0, Nat.divisors_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero]
    · rw [← sub_eq_zero, row_residual N q g hsupp m hmpos hm2]
      by_cases hqm : q ∣ m
      · obtain ⟨j, rfl⟩ := hqm
        have hj : j ≠ 0 := by rintro rfl; simp at hmpos
        rw [filter_dvd_divisors q j hq0 hj,
          Finset.sum_image (fun i _ k _ h => Nat.eq_of_mul_eq_mul_left hq0 h)]
        refine hR j ?_ ?_
        · have : y0 + q - 1 < (j + 1) * q := by
            rw [Nat.add_mul, one_mul, mul_comm]
            omega
          have := (Nat.div_lt_iff_lt_mul hq0).2 this
          omega
        · exact (Nat.le_div_iff_mul_le hq0).2 (by rw [mul_comm]; exact hm2)
      · rw [Finset.filter_false_of_mem, Finset.sum_empty]
        intro e he hqe
        exact hqm (hqe.trans (Nat.dvd_of_mem_divisors he))

/-! ### The pattern bound at `ρ = 4` -/

/-- **Pattern bound** (V279 §5): `4a − 4 ≤ b ≤ 4a` for `a = ⌈y0/q⌉`, `b = ⌊N/q⌋`,
`y0 = ⌈N/4⌉`. -/
theorem pattern_bound (N q : ℕ) (hq : 0 < q) : 4 * (((N + 3) / 4 + q - 1) / q) - 4 ≤ N / q ∧ N / q ≤ 4 * (((N + 3) / 4 + q - 1) / q) := by
  have h1 := Nat.div_add_mod ((N + 3) / 4 + q - 1) q
  have h2 := Nat.mod_lt ((N + 3) / 4 + q - 1) hq
  have hy1 : N ≤ 4 * ((N + 3) / 4) := by omega
  have hy2 : 4 * ((N + 3) / 4) ≤ N + 3 := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le hq).2
    rw [Nat.sub_mul, mul_assoc, mul_comm (((N + 3) / 4 + q - 1) / q) q]
    generalize q * (((N + 3) / 4 + q - 1) / q) = P at h1 ⊢
    generalize ((N + 3) / 4 + q - 1) % q = r at h1 h2
    generalize (N + 3) / 4 = y at h1 hy1 hy2
    omega
  · apply Nat.div_le_of_le_mul
    rw [mul_left_comm]
    generalize q * (((N + 3) / 4 + q - 1) / q) = P at h1 ⊢
    generalize ((N + 3) / 4 + q - 1) % q = r at h1 h2
    generalize (N + 3) / 4 = y at h1 hy1 hy2
    omega

/-! ### Anchor rigidity (V279 Link to E2-a, REVIEW_C2 item 2) -/

/-- For a prime `q` and `2 ≤ i < q`, `q * i` is not a prime power. -/
theorem vonMangoldt_mul_eq_zero (q i : ℕ) (hq : q.Prime) (hi2 : 2 ≤ i) (hiq : i < q) :
    ArithmeticFunction.vonMangoldt (q * i) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpp
  obtain ⟨p, k, hp, -, hpk⟩ := (isPrimePow_nat_iff _).1 hpp
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1
    (hq.dvd_of_dvd_pow (hpk ▸ dvd_mul_right q i))
  have hip : i ∣ p ^ k := hpk ▸ dvd_mul_left i q
  obtain ⟨l, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hip
  have hl : l ≠ 0 := by rintro rfl; simp at hi2
  have : p ≤ p ^ l := Nat.le_of_dvd (by positivity) (dvd_pow_self p hl)
  omega

/-- `a ≥ 2` and `2a − 1 ≤ b` for an anchor `q < y0`. -/
theorem anchor_ab (N q : ℕ) (hq : q.Prime) (hqy : q < (N + 3) / 4) :
    2 ≤ ((N + 3) / 4 + q - 1) / q ∧ 2 * (((N + 3) / 4 + q - 1) / q) - 1 ≤ N / q := by
  have ha : 2 ≤ ((N + 3) / 4 + q - 1) / q := (Nat.le_div_iff_mul_le hq.pos).2 (by omega)
  exact ⟨ha, by have := (pattern_bound N q hq.pos).1; omega⟩

/-- The anchor rows and signs, under (P) and (W). -/
theorem anchor_setup (N q : ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hqN : N < q * q)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n)
    (hW : ∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m)
    (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n) :
    (∀ i, 2 ≤ i → i ≤ N / q → 0 ≤ g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) ∧
    (∀ j, ((N + 3) / 4 + q - 1) / q ≤ j → j ≤ N / q →
        ∑ i ∈ Nat.divisors j, (g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) = 0) := by
  refine ⟨fun i hi2 hib => ?_, (anchor_reduction N ((N + 3) / 4) q g hq hsupp).1 hW⟩
  have hbq : N / q < q := (Nat.div_lt_iff_lt_mul hq.pos).2 hqN
  have hiN : q * i ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq.pos).1 hib
  rw [vonMangoldt_mul_eq_zero q i hq hi2 (by omega), sub_zero]
  exact hP (q * i) (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hq.ne_zero (by omega))) hiN

/-- Zero anchor deviation at `i = 1` forces `g = Λ` on `[1, N]`. -/
theorem eq_of_psi_one (N q : ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hqN : N < q * q)
    (hqy : q < (N + 3) / 4)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n)
    (hW : ∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m)
    (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n)
    (h0 : g (q * 1) - ArithmeticFunction.vonMangoldt (q * 1) = 0) :
    ∀ n, 1 ≤ n → n ≤ N → g n = ArithmeticFunction.vonMangoldt n := by
  obtain ⟨ha, hb⟩ := anchor_ab N q hq hqy
  obtain ⟨hpos, hrow⟩ := anchor_setup N q g hq hqN hP hW hsupp
  have hZ := lemma_Z _ _ (fun i => g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) ha hb
    hpos hrow
  intro n hn hnN
  by_cases hqn : q ∣ n
  · obtain ⟨i, rfl⟩ := hqn
    have hi : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, mul_zero] at hn; omega
      · exact h
    have hib : i ≤ N / q := (Nat.le_div_iff_mul_le hq.pos).2 (by rw [mul_comm]; exact hnN)
    have := hZ.2.1 h0 i hi hib
    simp only at this
    linarith
  · exact hsupp n hn hnN hqn

/-- **Anchor rigidity, conditional on the cover infeasibility `hS`.** -/
theorem rigidity_of_infeasible (N q : ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hqN : N < q * q) (hqy : q < (N + 3) / 4) (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hW : ∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m) (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n) (hS : ¬ CoverFeasible (((N + 3) / 4 + q - 1) / q) (N / q)) : ∀ n, 1 ≤ n → n ≤ N → g n = ArithmeticFunction.vonMangoldt n := by
  obtain ⟨ha, hb⟩ := anchor_ab N q hq hqy
  obtain ⟨hpos, hrow⟩ := anchor_setup N q g hq hqN hP hW hsupp
  have hZ := lemma_Z _ _ (fun i => g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) ha hb
    hpos hrow
  have h0 : g (q * 1) - ArithmeticFunction.vonMangoldt (q * 1) = 0 := by
    rcases eq_or_lt_of_le hZ.1 with h | h
    · exact h
    · exact absurd (hZ.2.2 h) hS
  exact eq_of_psi_one N q g hq hqN hqy hP hW hsupp h0

/-! ### E2-b: anchor perturbations -/

/-- Every perturbation `(t, c)` with `0 < t ≤ log q` and a cover `c` gives (W), (P), (B). -/
theorem perturbation_feasible (N q : ℕ) (hq : q.Prime) (hqN : N < q * q)
    (hqy : q < (N + 3) / 4) (t : ℝ) (c : ℕ → ℝ) (ht : 0 < t) (htq : t ≤ Real.log q)
    (hc0 : ∀ i, 2 ≤ i → i ≤ N / q → 0 ≤ c i)
    (hc1 : ∀ j, ((N + 3) / 4 + q - 1) / q ≤ j → j ≤ N / q →
      ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), c i = 1)
    (g' : ℕ → ℝ)
    (hsupp' : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g' n = ArithmeticFunction.vonMangoldt n)
    (hid' : ∀ i, 1 ≤ i → i ≤ N / q → g' (q * i) - ArithmeticFunction.vonMangoldt (q * i) =
      t * (-(if i = 1 then 1 else 0) + (if 2 ≤ i then c i else 0))) :
    (∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g' e = Real.log m) ∧
    (∀ n, 1 ≤ n → n ≤ N → 0 ≤ g' n) ∧ (∀ n, 1 ≤ n → n ≤ N → g' n ≤ Real.log n) := by
  obtain ⟨ha, hb⟩ := anchor_ab N q hq hqy
  have hbq : N / q < q := (Nat.div_lt_iff_lt_mul hq.pos).2 hqN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  -- c i ≤ 1 on [2, b]
  have hcle : ∀ i, 2 ≤ i → i ≤ N / q → c i ≤ 1 := by
    intro i hi2 hib
    obtain ⟨j, hja, hjb, hij⟩ := exists_multiple _ _ i hb (by omega) hib
    have hj0 : j ≠ 0 := by omega
    rw [← hc1 j hja hjb]
    refine Finset.single_le_sum (f := c) (fun k hk => ?_) ?_
    · rw [Finset.mem_filter, Nat.mem_divisors] at hk
      exact hc0 k hk.2 (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hk.1.1) hjb)
    · rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hij, hj0⟩, hi2⟩
  -- values on the multiples of q
  have hval : ∀ i, 1 ≤ i → i ≤ N / q →
      0 ≤ g' (q * i) ∧ g' (q * i) ≤ Real.log (q * i : ℕ) := by
    intro i hi hib
    have h := hid' i hi hib
    rcases eq_or_lt_of_le hi with h1 | h2
    · subst h1
      simp only [if_true, show ¬ (2 ≤ 1) by omega, if_false, mul_one] at h ⊢
      rw [ArithmeticFunction.vonMangoldt_apply_prime hq] at h
      have hlog : 0 ≤ Real.log q := Real.log_nonneg hq1
      constructor <;> linarith
    · have hne : i ≠ 1 := by omega
      simp only [hne, if_false, show 2 ≤ i from h2, if_true, neg_zero, zero_add] at h
      rw [vonMangoldt_mul_eq_zero q i hq h2 (by omega), sub_zero] at h
      rw [h]
      have hc := hc0 i h2 hib
      have hc' := hcle i h2 hib
      refine ⟨mul_nonneg ht.le hc, ?_⟩
      have hlogq : Real.log q ≤ Real.log (q * i : ℕ) := by
        apply Real.log_le_log (by linarith)
        push_cast
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi
        nlinarith
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine (anchor_reduction N ((N + 3) / 4) q g' hq hsupp').2 fun j hja hjb => ?_
    have hj0 : j ≠ 0 := by omega
    rw [sum_divisors_split j hj0]
    have hb1 : 1 ≤ N / q := by omega
    have h1 := hid' 1 le_rfl hb1
    simp only [if_true, show ¬ (2 ≤ 1) by omega, if_false, add_zero, mul_neg, mul_one] at h1
    have hsum : ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i),
        (g' (q * i) - ArithmeticFunction.vonMangoldt (q * i)) =
        ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), t * c i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hi
      have hij : i ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hi.1.1
      rw [hid' i (by omega) (by omega)]
      simp only [show i ≠ 1 by omega, if_false, hi.2, if_true, neg_zero, zero_add]
    rw [hsum, ← Finset.mul_sum, hc1 j hja hjb]
    simp only [mul_one]
    linarith
  · intro n hn hnN
    by_cases hqn : q ∣ n
    · obtain ⟨i, rfl⟩ := hqn
      have hi : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, mul_zero] at hn; omega
        · exact h
      exact (hval i hi ((Nat.le_div_iff_mul_le hq.pos).2 (by rw [mul_comm]; exact hnN))).1
    · rw [hsupp' n hn hnN hqn]; exact ArithmeticFunction.vonMangoldt_nonneg
  · intro n hn hnN
    by_cases hqn : q ∣ n
    · obtain ⟨i, rfl⟩ := hqn
      have hi : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, mul_zero] at hn; omega
        · exact h
      exact (hval i hi ((Nat.le_div_iff_mul_le hq.pos).2 (by rw [mul_comm]; exact hnN))).2
    · rw [hsupp' n hn hnN hqn]; exact ArithmeticFunction.vonMangoldt_le_log

/-- Every `(t, c)` is realized by some `g'` (equal to `Λ` off the multiples of `q`). -/
theorem perturbation_exists (N q : ℕ) (hq : q.Prime) (t : ℝ) (c : ℕ → ℝ) :
    ∃ g' : ℕ → ℝ,
      (∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g' n = ArithmeticFunction.vonMangoldt n) ∧
      ∀ i, 1 ≤ i → i ≤ N / q → g' (q * i) - ArithmeticFunction.vonMangoldt (q * i) =
        t * (-(if i = 1 then 1 else 0) + (if 2 ≤ i then c i else 0)) := by
  refine ⟨fun n => if q ∣ n then ArithmeticFunction.vonMangoldt n +
      t * (-(if n / q = 1 then 1 else 0) + (if 2 ≤ n / q then c (n / q) else 0))
    else ArithmeticFunction.vonMangoldt n, fun n _ _ hqn => by simp only [hqn, if_false],
    fun i _ _ => ?_⟩
  simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left i hq.pos]
  ring

/-- **E2-b (anchor perturbations).** Under the hypotheses of `rigidity_of_infeasible`
without `hS`, with (B) added: `g ≠ Λ` on `[1, N]` iff `g` is an anchor perturbation
`(t, c)` with `t ∈ (0, log q]` and a cover `c` of `S(a, b)`; and every such `(t, c)`
gives (W), (P), (B). -/
theorem anchor_perturbations (N q : ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hqN : N < q * q)
    (hqy : q < (N + 3) / 4)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n)
    (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n)
    (hW : ∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m)
    (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n) :
    ((∃ n, 1 ≤ n ∧ n ≤ N ∧ g n ≠ ArithmeticFunction.vonMangoldt n) ↔
      ∃ (t : ℝ) (c : ℕ → ℝ), 0 < t ∧ t ≤ Real.log q ∧
        (∀ i, 2 ≤ i → i ≤ N / q → 0 ≤ c i) ∧
        (∀ j, ((N + 3) / 4 + q - 1) / q ≤ j → j ≤ N / q →
          ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), c i = 1) ∧
        ∀ i, 1 ≤ i → i ≤ N / q → g (q * i) - ArithmeticFunction.vonMangoldt (q * i) =
          t * (-(if i = 1 then 1 else 0) + (if 2 ≤ i then c i else 0))) ∧
    ∀ (t : ℝ) (c : ℕ → ℝ), 0 < t → t ≤ Real.log q →
      (∀ i, 2 ≤ i → i ≤ N / q → 0 ≤ c i) →
      (∀ j, ((N + 3) / 4 + q - 1) / q ≤ j → j ≤ N / q →
          ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), c i = 1) →
      ∀ g' : ℕ → ℝ,
        (∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g' n = ArithmeticFunction.vonMangoldt n) →
        (∀ i, 1 ≤ i → i ≤ N / q → g' (q * i) - ArithmeticFunction.vonMangoldt (q * i) =
          t * (-(if i = 1 then 1 else 0) + (if 2 ≤ i then c i else 0))) →
        (∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g' e = Real.log m) ∧
        (∀ n, 1 ≤ n → n ≤ N → 0 ≤ g' n) ∧ (∀ n, 1 ≤ n → n ≤ N → g' n ≤ Real.log n) := by
  -- (B) is part of the stated hypotheses but is not needed by the proof.
  have _hB := hB
  obtain ⟨ha, hb⟩ := anchor_ab N q hq hqy
  obtain ⟨hpos, hrow⟩ := anchor_setup N q g hq hqN hP hW hsupp
  have hZ := lemma_Z _ _ (fun i => g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) ha hb
    hpos hrow
  have hqN' : q ≤ N := by omega
  have hb1 : 1 ≤ N / q := (Nat.le_div_iff_mul_le hq.pos).2 (by omega)
  refine ⟨⟨fun hne => ?_, fun hex => ?_⟩, fun t c ht htq hc0 hc1 g' hsupp' hid' =>
    perturbation_feasible N q hq hqN hqy t c ht htq hc0 hc1 g' hsupp' hid'⟩
  · -- a deviation forces ψ 1 < 0
    have hneg : g (q * 1) - ArithmeticFunction.vonMangoldt (q * 1) < 0 := by
      rcases eq_or_lt_of_le hZ.1 with h | h
      · obtain ⟨n, hn, hnN, hgn⟩ := hne
        exact absurd (eq_of_psi_one N q g hq hqN hqy hP hW hsupp h n hn hnN) hgn
      · exact h
    obtain ⟨hc0, hc1⟩ := cover_witness _ _ (fun i => g (q * i) -
      ArithmeticFunction.vonMangoldt (q * i)) (by omega) hpos hrow hneg
    simp only at hc0 hc1 hneg
    set t := -(g (q * 1) - ArithmeticFunction.vonMangoldt (q * 1)) with ht_def
    have ht : 0 < t := by linarith
    refine ⟨t, fun i => (g (q * i) - ArithmeticFunction.vonMangoldt (q * i)) / t, ht, ?_,
      hc0, hc1, fun i hi hib => ?_⟩
    · have hg := hP q (by have := hq.one_lt; omega) hqN'
      rw [ht_def, mul_one, ArithmeticFunction.vonMangoldt_apply_prime hq]
      linarith
    · rcases eq_or_lt_of_le hi with h1 | h2
      · subst h1
        simp only [if_true, show ¬ (2 ≤ 1) by omega, if_false, add_zero, mul_neg, mul_one]
        rw [ht_def]
        simp
      · simp only [show i ≠ 1 by omega, if_false, show 2 ≤ i from h2, if_true, neg_zero,
          zero_add]
        field_simp
  · obtain ⟨t, c, ht, -, -, -, hid⟩ := hex
    refine ⟨q, by have := hq.one_lt; omega, hqN', fun h => ?_⟩
    have h1 := hid 1 le_rfl hb1
    simp only [if_true, show ¬ (2 ≤ 1) by omega, if_false, add_zero, mul_one, mul_neg] at h1
    rw [h, sub_self] at h1
    linarith

/-! ### E2-c: anchors are disjoint -/

/-- **E2-c.** For distinct primes `q, q'` with `N < q²` and `N < q'²`, no `m ∈ [1, N]` is
divisible by both. -/
theorem anchors_disjoint (N q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime) (hne : q ≠ q')
    (hqN : N < q * q) (hqN' : N < q' * q') :
    ∀ m, 1 ≤ m → m ≤ N → ¬ (q ∣ m ∧ q' ∣ m) := by
  rintro m hm hmN ⟨h1, h2⟩
  have hcop : Nat.Coprime q q' := (Nat.coprime_primes hq hq').2 hne
  have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
  rcases le_total q q' with hqq | hqq
  · have : q * q ≤ q * q' := Nat.mul_le_mul_left q hqq
    omega
  · have : q' * q' ≤ q * q' := Nat.mul_le_mul_right q' hqq
    omega

/-! ### O6: window primes are pinned; Δ splits -/

/-- **O6 / O2 (second half).** -/
theorem window_primes_pinned (N y0 : ℕ) (g : ℕ → ℝ) (hy0 : 1 ≤ y0) (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n) (hW : ∀ m, y0 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m) : ∀ p, p.Prime → y0 ≤ p → p ≤ N → g p = Real.log p := by
  -- `hy0` is part of the stated hypotheses but is not needed by the proof.
  have _hy0 := hy0
  intro p hp hyp hpN
  have h1N : 1 ≤ N := le_trans hp.one_lt.le hpN
  have hg1 : g 1 = 0 := by
    have := hB 1 le_rfl h1N
    rw [Nat.cast_one, Real.log_one] at this
    exact le_antisymm this (hP 1 le_rfl h1N)
  have h := hW p hyp hpN
  rw [Nat.Prime.sum_divisors hp, hg1, add_zero] at h
  exact h

/-- **O6 (Δ splits).** -/
theorem delta_split (x w : ℝ) (N y0 : ℕ) (g : ℕ → ℝ) (hx : 1 ≤ x) (hw : 1 < w)
    (hy0x : y0 ≤ ⌈x⌉₊) (hwN : ⌈w * x⌉₊ ≤ N + 1) (hy0 : 1 ≤ y0)
    (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n)
    (hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n)
    (hW : ∀ m, y0 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m) :
    deltaW x w g = ∑ p ∈ (blk x w).filter Nat.Prime, kW x w p * Real.log p +
      ∑ a ∈ (blk x w).filter (fun a => ¬ a.Prime), kW x w a * g a := by
  -- `hx` and `hw` are part of the stated hypotheses but are not needed by the proof.
  have _hx := hx
  have _hw := hw
  unfold deltaW
  rw [← Finset.sum_filter_add_sum_filter_not (blk x w) Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter, blk, Finset.mem_Ico] at hp
  rw [window_primes_pinned N y0 g hy0 hP hB hW p hp.2 (by omega) (by omega)]

/-! ### O3 and the link to V265 -/

theorem rpow_neg_half {a : ℝ} (ha : 0 < a) : a ^ (-(1 / 2 : ℝ)) = Real.sqrt a / a := by
  rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, Real.sqrt_div_self', one_div]

/-- `k_I(a) = h_I · (1/a) − H_I · a^{-1/2}` on the block. -/
theorem kW_eq (x w : ℝ) (hx : 0 < x) (a : ℕ) (ha : a ∈ blk x w) :
    kW x w a = (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((1 : ℝ) / a) -
      (∑ n ∈ blk x w, (1 : ℝ) / n) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [kW, rpow_neg_half (pos_of_mem_blk hx ha)]
  ring

/-- **O3.** `Σ_{a ∈ I} k_I(a) = 0`. -/
theorem kW_sum_zero (x w : ℝ) (hx : 0 < x) : ∑ a ∈ blk x w, kW x w a = 0 := by
  rw [Finset.sum_congr rfl (kW_eq x w hx), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- **Link to V265.** `detBlk x w = Δ_I(Λ)`. -/
theorem detBlk_eq_deltaW (x w : ℝ) (hx : 0 < x) : detBlk x w = deltaW x w (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) := by
  have h1 : ∑ n ∈ blk x w, f n / n =
      ∑ n ∈ blk x w, (ArithmeticFunction.vonMangoldt n : ℝ) * ((1 : ℝ) / n) -
        ∑ n ∈ blk x w, (1 : ℝ) / n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [f]
    ring
  have h2 : ∑ n ∈ blk x w, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∑ n ∈ blk x w, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) -
        ∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [f]
    ring
  have h3 : deltaW x w (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) =
      (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          ∑ n ∈ blk x w, (ArithmeticFunction.vonMangoldt n : ℝ) * ((1 : ℝ) / n) -
        (∑ n ∈ blk x w, (1 : ℝ) / n) *
          ∑ n ∈ blk x w, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [deltaW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [kW_eq x w hx a ha]
    ring
  rw [h3, detBlk, h1, h2]
  ring

/-! ### O2: isolated primes -/

theorem two_mul_le_of_gcd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hne : n ≠ p)
    (hg : Nat.gcd p n ≠ 1) : 2 * p ≤ n := by
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p n) with h | h
  · exact absurd h hg
  · have hpn : p ∣ n := by rw [← h]; exact Nat.gcd_dvd_right p n
    obtain ⟨k, rfl⟩ := hpn
    have hk0 : k ≠ 0 := by rintro rfl; simp at hn
    have hk1 : k ≠ 1 := by rintro rfl; simp at hne
    have h2k : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left p h2k
    rw [mul_comm] at this
    exact this

/-- **O2 (isolated primes).** -/
theorem prime_isolated (x : ℝ) (hx : 0 < x) :
    (∀ p n : ℕ, p.Prime → p ∈ blk x 2 → n ∈ blk x 2 → n ≠ p → Nat.gcd p n = 1) ∧
    (∀ p n : ℕ, p.Prime → 2 * x ≤ p → p ∈ blk x 4 → n ∈ blk x 4 → n ≠ p →
      Nat.gcd p n = 1) := by
  constructor
  · intro p n hp hpb hnb hne
    by_contra hg
    have hn0 := pos_of_mem_blk hx hnb
    have h2 : ((2 * p : ℕ) : ℝ) ≤ n :=
      by exact_mod_cast two_mul_le_of_gcd hp (by exact_mod_cast hn0) hne hg
    push_cast at h2
    have := ((mem_blk x 2 p).1 hpb).1
    have := ((mem_blk x 2 n).1 hnb).2
    linarith
  · intro p n hp hpx hpb hnb hne
    by_contra hg
    have hn0 := pos_of_mem_blk hx hnb
    have h2 : ((2 * p : ℕ) : ℝ) ≤ n :=
      by exact_mod_cast two_mul_le_of_gcd hp (by exact_mod_cast hn0) hne hg
    push_cast at h2
    have := ((mem_blk x 4 n).1 hnb).2
    linarith

/-! ### O1: what (L) sees -/

theorem pB_weight_nonneg (q : ℕ × ℕ) (h : q.1 < q.2) :
    0 ≤ (Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2) := by
  have : (q.1 : ℝ) ≤ q.2 := by exact_mod_cast h.le
  exact div_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt this)) (by positivity)

/-- **O1.** The triangle inequality for `φ = g − Λ`, and invariance under constant shifts. -/
theorem pB_facts (B : Finset ℕ) (g : ℕ → ℝ) :
    pB B (fun n => g n - ArithmeticFunction.vonMangoldt n) ≤
        pB B g + pB B (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) ∧
      ∀ t : ℝ, pB B (fun n => g n + t) = pB B g := by
  constructor
  · simp only [pB]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_filter] at hq
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pB_weight_nonneg q hq.2.1)
    have e : g q.1 - ArithmeticFunction.vonMangoldt q.1 - (g q.2 - ArithmeticFunction.vonMangoldt q.2)
        = (g q.1 - g q.2) - (ArithmeticFunction.vonMangoldt q.1 - ArithmeticFunction.vonMangoldt q.2) := by
      ring
    rw [e]
    refine abs_le.2 ⟨?_, ?_⟩
    · have := neg_abs_le (g q.1 - g q.2)
      have := le_abs_self (ArithmeticFunction.vonMangoldt q.1 - ArithmeticFunction.vonMangoldt q.2)
      linarith
    · have := le_abs_self (g q.1 - g q.2)
      have := neg_abs_le (ArithmeticFunction.vonMangoldt q.1 - ArithmeticFunction.vonMangoldt q.2)
      linarith
  · intro t
    simp only [pB]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show g q.1 + t - (g q.2 + t) = g q.1 - g q.2 by ring]

/-! ### O4: noncoprime partners -/

/-- V275's multiples count (same statement and proof as V275 `card_dvd_le`). -/
theorem card_dvd_le {x w : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) {p : ℕ} (hp : 0 < p) :
    (((blk x w).filter (fun b => p ∣ b)).card : ℝ) ≤ (w - 1) * x / p + 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hcard : ((blk x w).filter (fun b => p ∣ b)).card ≤
      (Finset.Ico ⌈x / p⌉₊ ⌈w * x / p⌉₊).card := by
    apply Finset.card_le_card_of_injOn (fun b => b / p)
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter, mem_blk] at hb
      obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hb
      show p * j / p ∈ (Finset.Ico ⌈x / p⌉₊ ⌈w * x / p⌉₊ : Finset ℕ)
      rw [Nat.mul_div_cancel_left j hp, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
      push_cast at h1 h2
      constructor
      · rw [div_le_iff₀ hp']
        linarith
      · rw [lt_div_iff₀ hp']
        linarith
    · intro b1 hb1 b2 hb2 h
      rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
      obtain ⟨_, j1, rfl⟩ := hb1
      obtain ⟨_, j2, rfl⟩ := hb2
      have h' : p * j1 / p = p * j2 / p := h
      rw [Nat.mul_div_cancel_left j1 hp, Nat.mul_div_cancel_left j2 hp] at h'
      rw [h']
  rw [Nat.card_Ico] at hcard
  have hA := Nat.le_ceil (x / p)
  have hwx : 0 ≤ w * x := mul_nonneg (by linarith) hx
  have hB := Nat.ceil_lt_add_one (div_nonneg hwx hp'.le)
  have hxp : x / p ≤ w * x / p := div_le_div_of_nonneg_right (by nlinarith) hp'.le
  calc (((blk x w).filter (fun b => p ∣ b)).card : ℝ)
      ≤ ((⌈w * x / p⌉₊ - ⌈x / p⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (⌈w * x / p⌉₊ : ℝ) - ⌈x / p⌉₊ := by rw [Nat.cast_sub (Nat.ceil_mono hxp)]
    _ ≤ (w - 1) * x / p + 1 := by
        have : (w - 1) * x / p = w * x / p - x / p := by ring
        rw [this]
        linarith

/-- **O4 (noncoprime partners).** -/
theorem noncoprime_partners (x w : ℝ) (a : ℕ) (hx : 0 ≤ x) (hw : 1 ≤ w) (ha : 1 ≤ a) :
    ((blk x w).filter (fun n => 1 < Nat.gcd a n)).card ≤
        ∑ p ∈ a.primeFactors, ((blk x w).filter (fun n => p ∣ n)).card ∧
      ∀ p ∈ a.primeFactors,
        (((blk x w).filter (fun n => p ∣ n)).card : ℝ) ≤ (w - 1) * x / p + 1 := by
  refine ⟨?_, fun p hp => card_dvd_le hx hw (Nat.prime_of_mem_primeFactors hp).pos⟩
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro n hn
  rw [Finset.mem_filter] at hn
  rw [Finset.mem_biUnion]
  have hr := Nat.minFac_prime (show Nat.gcd a n ≠ 1 by omega)
  refine ⟨(Nat.gcd a n).minFac, ?_, ?_⟩
  · rw [Nat.mem_primeFactors]
    exact ⟨hr, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a n), by omega⟩
  · rw [Finset.mem_filter]
    exact ⟨hn.1, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a n)⟩

end DesertTargetAudit.V282
