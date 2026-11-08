import Mathlib
import CoverData

/-!
# V281: infeasibility of the single-anchor cover problem S(a, b)

Object (V279 PACKET §0, V281 PACKET `definitions`): `CoverFeasible a b` says that some
`c : ℕ → ℝ`, nonnegative on `2 ≤ i ≤ b`, has `∑_{i ∣ j, i ≥ 2} c i = 1` for every row
`a ≤ j ≤ b` (sum over `(Nat.divisors j).filter (2 ≤ ·)`).

Main results (V279 PACKET §§4–7, consolidated statement of RESULT.md):
- `cover_mono` (Lemma M), `cover_feasible_short` (§4, `b ≤ 2a − 1`);
- `pair_certificate` (Lemma P, an arbitrary list `W` of pairs `(d, p)`) and its existential
  form `pair_certificate_exists`; `farkas_certificate` (general integer Farkas certificate);
- `three_smooth_gap` (Lemma S), `lemma_C` (Lemma C, consolidated §7 pairs);
- `finite_range` (`10 ≤ a ≤ 191`, kernel-checked Lemma P data from `CoverData`);
- `cover_infeasible` (Theorem AR: `a ≥ 10`, `b ≥ 4a − 4`);
- `small_patterns` (`2 ≤ a ≤ 9`, `4a − 4 ≤ b ≤ 4a`: exactly the 13 V278 E2 patterns).

The finite checks are Boolean functions proved sound and evaluated by `decide +kernel`
(kernel reduction only).
-/

open Finset

namespace DesertTargetAudit.V281

/-- The single-anchor cover problem S(a, b) of V279 over ℝ (V281 PACKET, verbatim). -/
def CoverFeasible (a b : ℕ) : Prop := ∃ c : ℕ → ℝ, (∀ i, 2 ≤ i → i ≤ b → 0 ≤ c i) ∧ ∀ j, a ≤ j → j ≤ b → ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), c i = 1

/-! ## Lemma M and the short range -/

/-- Lemma M: feasibility passes from `b'` down to every `b ≤ b'`. -/
theorem cover_mono (a b b' : ℕ) (hbb : b ≤ b') (h : CoverFeasible a b') : CoverFeasible a b := by
  obtain ⟨c, hc0, hc1⟩ := h
  exact ⟨c, fun i h2 hi => hc0 i h2 (hi.trans hbb), fun j hj1 hj2 => hc1 j hj1 (hj2.trans hbb)⟩

/-- §4: for `a ≥ 2` and `b ≤ 2a − 1`, `c = 1` on `[a, ∞)` and `0` below is a cover. -/
theorem cover_feasible_short (a b : ℕ) (ha : 2 ≤ a) (hb : b ≤ 2 * a - 1) : CoverFeasible a b := by
  refine ⟨fun i => if a ≤ i then 1 else 0, fun i _ _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  intro j hj1 hj2
  have hj0 : j ≠ 0 := by omega
  have hset : ((Nat.divisors j).filter (fun i => 2 ≤ i)).filter (fun i => a ≤ i) = {j} := by
    ext i
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hij, -⟩, -⟩, hai⟩
      obtain ⟨k, hk⟩ := hij
      rcases k with _ | _ | k
      · omega
      · rw [hk]; ring
      · exfalso
        have : i * (k + 1 + 1) = i * k + 2 * i := by ring
        omega
    · rintro rfl
      exact ⟨⟨⟨dvd_rfl, hj0⟩, by omega⟩, hj1⟩
  rw [Finset.sum_boole, hset, Finset.card_singleton, Nat.cast_one]

/-! ## Lemma P (pair certificates) -/

/-- The zero-forcing step of Lemma P: rows `p d` and `d` (both in `[a, b]`) force `c i = 0` for
every `i ≥ 2` with `i ∣ p d` and `i ∤ d`. -/
theorem zero_of_pair {a b : ℕ} {c : ℕ → ℝ} (hc0 : ∀ i, 2 ≤ i → i ≤ b → 0 ≤ c i)
    (hc1 : ∀ j, a ≤ j → j ≤ b → ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), c i = 1)
    {d p i : ℕ} (hp : p.Prime) (had : a ≤ d) (hpb : p * d ≤ b) (hi : i ∣ p * d)
    (hni : ¬ i ∣ d) (h2 : 2 ≤ i) : c i = 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hni (dvd_zero i)
  have hpd0 : p * d ≠ 0 := mul_ne_zero hp.ne_zero hd0
  have hdpd : d ≤ p * d := Nat.le_mul_of_pos_left d hp.pos
  have hsub : (Nat.divisors d).filter (fun i => 2 ≤ i) ⊆ (Nat.divisors (p * d)).filter (fun i => 2 ≤ i) :=
    Finset.filter_subset_filter _ (Nat.divisors_subset_of_dvd hpd0 (dvd_mul_left d p))
  have h1 := hc1 (p * d) (had.trans hdpd) hpb
  have h1' := hc1 d had (hdpd.trans hpb)
  rw [← Finset.sum_sdiff hsub, h1'] at h1
  have hs : ∑ x ∈ ((Nat.divisors (p * d)).filter (fun i => 2 ≤ i)) \
      ((Nat.divisors d).filter (fun i => 2 ≤ i)), c x = 0 := by linarith
  have hnn : ∀ x ∈ ((Nat.divisors (p * d)).filter (fun i => 2 ≤ i)) \
      ((Nat.divisors d).filter (fun i => 2 ≤ i)), 0 ≤ c x := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors] at hx
    exact hc0 x hx.1.2 ((Nat.le_of_dvd (Nat.pos_of_ne_zero hpd0) hx.1.1.1).trans hpb)
  apply (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨⟨⟨hi, hpd0⟩, h2⟩, fun h => hni h.1.1⟩

/-- Lemma P, existential form: if every divisor `i ≥ 2` of a row `j0 ∈ [a, b]` is covered by
some pair `(d, p)` (`p` prime, `a ≤ d`, `p d ≤ b`, `i ∣ p d`, `i ∤ d`), S(a, b) is infeasible. -/
theorem pair_certificate_exists (a b j0 : ℕ) (haj : a ≤ j0) (hjb : j0 ≤ b)
    (hcov : ∀ i ∈ Nat.divisors j0, 2 ≤ i →
      ∃ d p : ℕ, p.Prime ∧ a ≤ d ∧ p * d ≤ b ∧ i ∣ p * d ∧ ¬ i ∣ d) :
    ¬ CoverFeasible a b := by
  rintro ⟨c, hc0, hc1⟩
  have hj := hc1 j0 haj hjb
  have hz : ∑ i ∈ (Nat.divisors j0).filter (fun i => 2 ≤ i), c i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨d, p, hp, had, hpb, h1, h2⟩ := hcov i hi.1 hi.2
    exact zero_of_pair hc0 hc1 hp had hpb h1 h2 hi.2
  linarith

/-- Lemma P (V279 PACKET §5, V281 amendment V281-2), for an arbitrary finite list `W` of pairs
`w = (d, p)` (`w.1 = d`, `w.2 = p`). -/
theorem pair_certificate (a b j0 : ℕ) (W : List (ℕ × ℕ)) (haj : a ≤ j0) (hjb : j0 ≤ b)
    (hW : ∀ w ∈ W, w.2.Prime ∧ a ≤ w.1 ∧ w.2 * w.1 ≤ b)
    (hcov : ∀ i ∈ Nat.divisors j0, 2 ≤ i → ∃ w ∈ W, i ∣ w.2 * w.1 ∧ ¬ i ∣ w.1) :
    ¬ CoverFeasible a b := by
  apply pair_certificate_exists a b j0 haj hjb
  intro i hi h2
  obtain ⟨w, hw, h1, h1'⟩ := hcov i hi h2
  obtain ⟨hp, had, hpb⟩ := hW w hw
  exact ⟨w.1, w.2, hp, had, hpb, h1, h1'⟩

/-! ## General Farkas certificates -/

/-- Farkas soundness: a row vector `y` on `[a, b]` with negative total and nonnegative column
sums `∑_{j ∈ [a, b], i ∣ j} y j` for every `2 ≤ i ≤ b` excludes a cover. -/
theorem farkas_certificate (a b : ℕ) (ha : 1 ≤ a) (y : ℕ → ℝ)
    (hsum : ∑ j ∈ Finset.Icc a b, y j < 0)
    (hcol : ∀ i, 2 ≤ i → i ≤ b → 0 ≤ ∑ j ∈ (Finset.Icc a b).filter (fun j => i ∣ j), y j) :
    ¬ CoverFeasible a b := by
  rintro ⟨c, hc0, hc1⟩
  have key : ∑ j ∈ Finset.Icc a b, y j =
      ∑ i ∈ Finset.Icc 2 b, c i * ∑ j ∈ (Finset.Icc a b).filter (fun j => i ∣ j), y j := by
    calc ∑ j ∈ Finset.Icc a b, y j
        = ∑ j ∈ Finset.Icc a b, ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), y j * c i := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [← Finset.mul_sum, hc1 j hj.1 hj.2, mul_one]
      _ = ∑ i ∈ Finset.Icc 2 b, ∑ j ∈ (Finset.Icc a b).filter (fun j => i ∣ j), y j * c i := by
          apply Finset.sum_comm'
          intro j i
          simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨haj, hjb⟩, ⟨hij, hj0⟩, h2⟩
            exact ⟨⟨⟨haj, hjb⟩, hij⟩, h2, (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hij).trans hjb⟩
          · rintro ⟨⟨⟨haj, hjb⟩, hij⟩, h2, -⟩
            exact ⟨⟨haj, hjb⟩, ⟨hij, by omega⟩, h2⟩
      _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hnn : 0 ≤ ∑ i ∈ Finset.Icc 2 b, c i * ∑ j ∈ (Finset.Icc a b).filter (fun j => i ∣ j), y j := by
    apply Finset.sum_nonneg
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact mul_nonneg (hc0 i hi.1 hi.2) (hcol i hi.1 hi.2)
  linarith

/-! ## Lemma S (3-smooth gaps) -/

/-- Lemma S: every real `X ≥ 48` has a 3-smooth integer in `(X, 32X/27]`. -/
theorem three_smooth_gap (X : ℝ) (hX : 48 ≤ X) : ∃ α β : ℕ, X < (2 : ℝ) ^ α * 3 ^ β ∧ (2 : ℝ) ^ α * 3 ^ β ≤ 32 * X / 27 := by
  have hbound : ∀ α β : ℕ, (2 : ℝ) ^ α * 3 ^ β ≤ X → α < ⌊X⌋₊ + 1 ∧ β < ⌊X⌋₊ + 1 := by
    intro α β h
    have h2 : (1 : ℝ) ≤ 2 ^ α := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ 3 ^ β := one_le_pow₀ (by norm_num)
    have hα : (α : ℝ) < 2 ^ α := by exact_mod_cast (Nat.lt_two_pow_self (n := α))
    have hβ : (β : ℝ) < 3 ^ β := by
      exact_mod_cast (Nat.lt_pow_self (n := β) (by norm_num : 1 < 3))
    have hαX : (α : ℝ) ≤ X := by nlinarith
    have hβX : (β : ℝ) ≤ X := by nlinarith
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hαX), Nat.lt_succ_of_le (Nat.le_floor hβX)⟩
  set T := ((Finset.range (⌊X⌋₊ + 1)) ×ˢ (Finset.range (⌊X⌋₊ + 1))).filter
    (fun q : ℕ × ℕ => (2 : ℝ) ^ q.1 * 3 ^ q.2 ≤ X) with hTdef
  have hmemT : ∀ α β : ℕ, (2 : ℝ) ^ α * 3 ^ β ≤ X → (α, β) ∈ T := by
    intro α β h
    have hb := hbound α β h
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hb.1, hb.2⟩, h⟩
  have hT : (4, 1) ∈ T := hmemT 4 1 (by norm_num; linarith)
  obtain ⟨⟨α, β⟩, hqT, hmax⟩ :=
    Finset.exists_max_image T (fun q : ℕ × ℕ => (2 : ℝ) ^ q.1 * 3 ^ q.2) ⟨_, hT⟩
  simp only [hTdef, Finset.mem_filter] at hqT
  have hqX : (2 : ℝ) ^ α * 3 ^ β ≤ X := hqT.2
  have hmax' : ∀ α' β' : ℕ, (2 : ℝ) ^ α' * 3 ^ β' ≤ X → (2 : ℝ) ^ α' * 3 ^ β' ≤ 2 ^ α * 3 ^ β :=
    fun α' β' h => hmax (α', β') (hmemT α' β' h)
  have h48 : (48 : ℝ) ≤ 2 ^ α * 3 ^ β := by
    have := hmax (4, 1) hT
    norm_num at this
    linarith
  by_cases hα3 : 3 ≤ α
  · obtain ⟨α₁, rfl⟩ := Nat.exists_eq_add_of_le hα3
    have hu : (0 : ℝ) < 2 ^ α₁ * 3 ^ β := by positivity
    have e : (2 : ℝ) ^ (3 + α₁) * 3 ^ β = 8 * (2 ^ α₁ * 3 ^ β) := by ring
    have e' : (2 : ℝ) ^ α₁ * 3 ^ (β + 2) = 9 * (2 ^ α₁ * 3 ^ β) := by ring
    refine ⟨α₁, β + 2, ?_, ?_⟩
    · by_contra hle
      push_neg at hle
      have := hmax' α₁ (β + 2) hle
      rw [e, e'] at this
      linarith
    · rw [e']
      rw [e] at hqX
      linarith
  · by_cases hβ3 : 3 ≤ β
    · obtain ⟨β₁, rfl⟩ := Nat.exists_eq_add_of_le hβ3
      have hu : (0 : ℝ) < 2 ^ α * 3 ^ β₁ := by positivity
      have e : (2 : ℝ) ^ α * 3 ^ (3 + β₁) = 27 * (2 ^ α * 3 ^ β₁) := by ring
      have e' : (2 : ℝ) ^ (α + 5) * 3 ^ β₁ = 32 * (2 ^ α * 3 ^ β₁) := by ring
      refine ⟨α + 5, β₁, ?_, ?_⟩
      · by_contra hle
        push_neg at hle
        have := hmax' (α + 5) β₁ hle
        rw [e, e'] at this
        linarith
      · rw [e']
        rw [e] at hqX
        linarith
    · exfalso
      push_neg at hα3 hβ3
      interval_cases α <;> interval_cases β <;> norm_num at h48

/-! ## Lemma C (one-row certificate, consolidated §7 pairs) -/

/-- `p d = i k` with `p ∤ k` forces `i ∤ d`. -/
theorem not_dvd_of_mul_eq {i d p k : ℕ} (hi : 0 < i) (hpd : p * d = i * k) (hk : ¬ p ∣ k) :
    ¬ i ∣ d := by
  rintro ⟨m, rfl⟩
  apply hk
  have : i * (p * m) = i * k := by rw [← hpd]; ring
  exact ⟨m, (Nat.eq_of_mul_eq_mul_left hi this).symm⟩

/-- Lemma C coverage (PACKET §7 consolidated statement), with `α = α₁ + 2`, `β = β₁ + 1`:
every divisor `i ≥ 2` of `j0 = 2^α 3^β ∈ [3a, 4a − 4]` is covered by a pair `(d, p)`. -/
theorem lemma_C_cover (a α₁ β₁ : ℕ) (ha : 7 ≤ a) (hlo : 3 * a ≤ 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1))
    (hhi : 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1) ≤ 4 * a - 4) :
    ∀ i ∈ Nat.divisors (2 ^ (α₁ + 2) * 3 ^ (β₁ + 1)), 2 ≤ i →
      ∃ d p : ℕ, p.Prime ∧ a ≤ d ∧ p * d ≤ 4 * a - 4 ∧ i ∣ p * d ∧ ¬ i ∣ d := by
  intro i hi h2
  have hiJ : i ∣ 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1) := Nat.dvd_of_mem_divisors hi
  have h3 : 3 * (2 ^ (α₁ + 2) * 3 ^ β₁) = 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1) := by ring
  have h2' : 2 * (2 ^ (α₁ + 1) * 3 ^ (β₁ + 1)) = 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1) := by ring
  generalize hJ : 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1) = J at hlo hhi hiJ h3 h2'
  generalize hd3 : 2 ^ (α₁ + 2) * 3 ^ β₁ = d3 at h3
  generalize hd2 : 2 ^ (α₁ + 1) * 3 ^ (β₁ + 1) = d2 at h2'
  by_cases hia : a ≤ i
  · -- i ≥ a: i = J / k with k ∈ {1, 2, 3}
    obtain ⟨k, hk⟩ := hiJ
    have hk4 : k < 4 := by
      by_contra hk4
      push_neg at hk4
      have : i * 4 ≤ i * k := Nat.mul_le_mul_left i hk4
      omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        omega
      · exact hk0
    have hi0 : 0 < i := by omega
    interval_cases k
    · refine ⟨d3, 3, Nat.prime_three, by omega, by omega, ⟨1, by omega⟩, ?_⟩
      exact not_dvd_of_mul_eq (p := 3) (k := 1) hi0 (by omega) (by norm_num)
    · refine ⟨d3, 3, Nat.prime_three, by omega, by omega, ⟨2, by omega⟩, ?_⟩
      exact not_dvd_of_mul_eq (p := 3) (k := 2) hi0 (by omega) (by norm_num)
    · refine ⟨d2, 2, Nat.prime_two, by omega, by omega, ⟨3, by omega⟩, ?_⟩
      exact not_dvd_of_mul_eq (p := 2) (k := 3) hi0 (by omega) (by norm_num)
  · push_neg at hia
    by_cases hev : 2 ∣ i
    · -- i < a even: d ∈ [a, 2a − 2] with d ≡ i/2 (mod i)
      obtain ⟨h, rfl⟩ := hev
      have hh : 0 < h := by omega
      have hdm := Nat.div_add_mod (a + h - 1) (2 * h)
      have hml := Nat.mod_lt (a + h - 1) (show 0 < 2 * h by omega)
      generalize (a + h - 1) / (2 * h) = q at hdm hml
      generalize (a + h - 1) % (2 * h) = r at hdm hml
      refine ⟨h + 2 * h * q, 2, Nat.prime_two, by omega, by omega, ⟨1 + 2 * q, by ring⟩, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · -- i < a odd: i = 3^t
      have hcop : Nat.Coprime i (2 ^ (α₁ + 2)) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hev).symm
      have hiJ' : i ∣ 2 ^ (α₁ + 2) * 3 ^ (β₁ + 1) := hJ ▸ hiJ
      have hi3 : i ∣ 3 ^ (β₁ + 1) := hcop.dvd_of_dvd_mul_left hiJ'
      obtain ⟨t, ht, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hi3
      obtain ⟨t₁, rfl⟩ : ∃ t₁, t = t₁ + 1 := by
        rcases t with _ | t₁
        · norm_num at h2
        · exact ⟨t₁, rfl⟩
      rcases Nat.lt_or_ge (t₁ + 1) (β₁ + 1) with htb | htb
      · -- t ≤ β − 1: R = 3^(t−1), two consecutive multiples of R in I3
        obtain ⟨e, he⟩ : ∃ e, β₁ = t₁ + 1 + e := ⟨β₁ - t₁ - 1, by omega⟩
        have hR1 : 1 ≤ 3 ^ t₁ := Nat.one_le_pow _ _ (by norm_num)
        have h36 : 36 * 3 ^ t₁ ≤ J := by
          have hJe : J = 36 * 3 ^ t₁ * (2 ^ α₁ * 3 ^ e) := by rw [← hJ, he]; ring
          have h1 : 1 ≤ 2 ^ α₁ * 3 ^ e := Nat.one_le_iff_ne_zero.2 (by positivity)
          rw [hJe]
          calc 36 * 3 ^ t₁ = 36 * 3 ^ t₁ * 1 := by ring
            _ ≤ 36 * 3 ^ t₁ * (2 ^ α₁ * 3 ^ e) := Nat.mul_le_mul_left _ h1
        have hdm := Nat.div_add_mod (a + 3 ^ t₁ - 1) (3 ^ t₁)
        have hml := Nat.mod_lt (a + 3 ^ t₁ - 1) (show 0 < 3 ^ t₁ by omega)
        generalize (a + 3 ^ t₁ - 1) / 3 ^ t₁ = q at hdm hml
        generalize (a + 3 ^ t₁ - 1) % 3 ^ t₁ = r at hdm hml
        have hpow : 3 ^ (t₁ + 1) = 3 ^ t₁ * 3 := pow_succ 3 t₁
        have hpos : 0 < 3 ^ t₁ := by positivity
        by_cases h3q : 3 ∣ q
        · have e1 : 3 ^ t₁ * (q + 1) = 3 ^ t₁ * q + 3 ^ t₁ := by ring
          refine ⟨3 ^ t₁ * (q + 1), 3, Nat.prime_three, by omega, by omega,
            ⟨q + 1, by rw [hpow]; ring⟩, ?_⟩
          rw [hpow, Nat.mul_dvd_mul_iff_left hpos]
          omega
        · refine ⟨3 ^ t₁ * q, 3, Nat.prime_three, by omega, by omega,
            ⟨q, by rw [hpow]; ring⟩, ?_⟩
          rw [hpow, Nat.mul_dvd_mul_iff_left hpos]
          exact h3q
      · -- t = β: the pair (j0/3, 3)
        have htβ : t₁ = β₁ := by omega
        subst htβ
        refine ⟨d3, 3, Nat.prime_three, by omega, by omega, h3 ▸ hiJ, ?_⟩
        intro hdv
        rw [← hd3] at hdv
        have hcop' : Nat.Coprime (3 ^ (t₁ + 1)) (2 ^ (α₁ + 2)) := Nat.Coprime.pow _ _ (by norm_num)
        have h33 := hcop'.dvd_of_dvd_mul_left hdv
        have hle := Nat.le_of_dvd (by positivity) h33
        have hpow : 3 ^ (t₁ + 1) = 3 ^ t₁ * 3 := pow_succ 3 t₁
        have hpos : 0 < 3 ^ t₁ := by positivity
        omega

/-- Lemma C (V281 PACKET `lemma_C`): for `a ≥ 7` and `j0 = 2^α 3^β ∈ [3a, 4a − 4]` with
`α ≥ 2`, `β ≥ 1`, S(a, 4a − 4) is infeasible (Lemma P with the §7 pairs). -/
theorem lemma_C (a j0 α β : ℕ) (ha : 7 ≤ a) (hj : j0 = 2 ^ α * 3 ^ β) (hα : 2 ≤ α) (hβ : 1 ≤ β)
    (hlo : 3 * a ≤ j0) (hhi : j0 ≤ 4 * a - 4) : ¬ CoverFeasible a (4 * a - 4) := by
  obtain ⟨α₁, rfl⟩ : ∃ α₁, α = α₁ + 2 := ⟨α - 2, by omega⟩
  obtain ⟨β₁, rfl⟩ : ∃ β₁, β = β₁ + 1 := ⟨β - 1, by omega⟩
  subst hj
  exact pair_certificate_exists a (4 * a - 4) _ (by omega) hhi (lemma_C_cover a α₁ β₁ ha hlo hhi)

/-! ## Kernel-checked finite certificates -/

/-- Boolean Lemma P check: `j0 ∈ [a, b]`; every pair has `p ∈ {2, 3}`, `a ≤ d`, `p d ≤ b`; every
`i ≤ j0` with `2 ≤ i` and `i ∣ j0` is covered. -/
def checkPair (a b j0 : ℕ) (W : List (ℕ × ℕ)) : Bool :=
  decide (a ≤ j0) && decide (j0 ≤ b) &&
  W.all (fun w => (w.2 == 2 || w.2 == 3) && decide (a ≤ w.1) && decide (w.2 * w.1 ≤ b)) &&
  (List.range (j0 + 1)).all (fun i => !(decide (2 ≤ i) && decide (i ∣ j0)) ||
    W.any (fun w => decide (i ∣ w.2 * w.1) && !decide (i ∣ w.1)))

theorem checkPair_sound (a b j0 : ℕ) (W : List (ℕ × ℕ)) (h : checkPair a b j0 W = true) :
    ¬ CoverFeasible a b := by
  unfold checkPair at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [List.all_eq_true] at h3 h4
  apply pair_certificate a b j0 W (of_decide_eq_true h1) (of_decide_eq_true h2)
  · intro w hw
    have hw' := h3 w hw
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hw'
    obtain ⟨⟨hp, had⟩, hpb⟩ := hw'
    refine ⟨?_, of_decide_eq_true had, of_decide_eq_true hpb⟩
    rcases hp with hp | hp <;> rw [hp]
    · exact Nat.prime_two
    · exact Nat.prime_three
  · intro i hi h2i
    have hij : i ∣ j0 := Nat.dvd_of_mem_divisors hi
    have hj0 : j0 ≠ 0 := (Nat.mem_divisors.1 hi).2
    have hle : i < j0 + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hij)
    have hc := h4 i (List.mem_range.2 hle)
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exfalso
      simp [h2i, hij] at hc
    · rw [List.any_eq_true] at hc
      obtain ⟨w, hw, hw2⟩ := hc
      rw [Bool.and_eq_true] at hw2
      exact ⟨w, hw, of_decide_eq_true hw2.1, by simpa using hw2.2⟩

/-- Kernel check of the Lemma P data for every `10 ≤ a ≤ 191` at `b = 4a − 4`. -/
def finiteCheck : Bool :=
  (List.range 192).all (fun a => !(decide (10 ≤ a)) ||
    match finiteData.lookup a with
    | some e => checkPair a (4 * a - 4) e.1 e.2
    | none => false)

theorem finiteCheck_eq : finiteCheck = true := by decide +kernel

/-- Theorem AR for `10 ≤ a ≤ 191` at `b = 4a − 4` (kernel-checked Lemma P certificates). -/
theorem finite_range (a : ℕ) (ha : 10 ≤ a) (ha' : a ≤ 191) : ¬ CoverFeasible a (4 * a - 4) := by
  have h := finiteCheck_eq
  unfold finiteCheck at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.2 (by omega))
  generalize finiteData.lookup a = o at h1
  cases o with
  | none =>
    simp at h1
    omega
  | some e =>
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · simp [ha] at h1
    · exact checkPair_sound _ _ _ _ h1

/-! ## Theorem AR -/

/-- Theorem AR (V279 RESULT, consolidated statement): for `a ≥ 10` and `b ≥ 4a − 4`, S(a, b) is
infeasible. `a ≥ 192`: Lemma S with `X = a/4` and Lemma C with `j0 = 12 m`; `10 ≤ a ≤ 191`:
`finite_range`; larger `b`: Lemma M. -/
theorem cover_infeasible (a b : ℕ) (ha : 10 ≤ a) (hb : 4 * a - 4 ≤ b) : ¬ CoverFeasible a b := by
  intro h
  have h' := cover_mono a (4 * a - 4) b hb h
  by_cases hlarge : 192 ≤ a
  · have ha' : (192 : ℝ) ≤ a := by exact_mod_cast hlarge
    obtain ⟨α, β, h1, h2⟩ := three_smooth_gap ((a : ℝ) / 4) (by linarith)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ α * 3 ^ β := ⟨_, rfl⟩
    have e : (m : ℝ) = (2 : ℝ) ^ α * 3 ^ β := by rw [hm]; push_cast; ring
    have hm1 : a < 4 * m := by
      have : (a : ℝ) < 4 * (m : ℝ) := by rw [e]; linarith
      exact_mod_cast this
    have hm2 : 27 * m ≤ 8 * a := by
      have : (27 : ℝ) * m ≤ 8 * a := by rw [e]; linarith
      exact_mod_cast this
    exact lemma_C a (12 * m) (α + 2) (β + 1) (by omega) (by rw [hm]; ring) (by omega) (by omega)
      (by omega) (by omega) h'
  · exact finite_range a ha (by omega) h'

/-! ## The small patterns `2 ≤ a ≤ 9`, `4a − 4 ≤ b ≤ 4a` -/

/-- `∑_{i < n} g i`, by structural recursion (kernel-evaluable). -/
def sumBelow (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumBelow g n + g n

theorem sumBelow_eq (g : ℕ → ℤ) (n : ℕ) : sumBelow g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, ih, Finset.sum_range_succ]

/-- The row sum `∑_{2 ≤ i, i ∣ j} g i`, computed over `i < j + 1`. -/
def rowZ (g : ℕ → ℤ) (j : ℕ) : ℤ := sumBelow (fun i => if 2 ≤ i ∧ i ∣ j then g i else 0) (j + 1)

theorem divisorSum_eq (g : ℕ → ℤ) (j : ℕ) (hj : j ≠ 0) :
    ∑ i ∈ (Nat.divisors j).filter (fun i => 2 ≤ i), g i = rowZ g j := by
  have hset : (Nat.divisors j).filter (fun i => 2 ≤ i) =
      (Finset.range (j + 1)).filter (fun i => 2 ≤ i ∧ i ∣ j) := by
    ext i
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hij, -⟩, h2⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hij), h2, hij⟩
    · rintro ⟨-, h2, hij⟩
      exact ⟨⟨hij, hj⟩, h2⟩
  rw [hset, Finset.sum_filter, rowZ, sumBelow_eq]

theorem iccSum_eq (g : ℕ → ℤ) (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, g j = sumBelow (fun j => if a ≤ j then g j else 0) (b + 1) := by
  have hset : Finset.Icc a b = (Finset.range (b + 1)).filter (fun j => a ≤ j) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset, Finset.sum_filter, sumBelow_eq]

theorem colSum_eq (g : ℕ → ℤ) (a b i : ℕ) :
    ∑ j ∈ (Finset.Icc a b).filter (fun j => i ∣ j), g j =
      sumBelow (fun j => if a ≤ j ∧ i ∣ j then g j else 0) (b + 1) := by
  have hset : (Finset.Icc a b).filter (fun j => i ∣ j) =
      (Finset.range (b + 1)).filter (fun j => a ≤ j ∧ i ∣ j) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h2, by omega⟩, h3⟩
  rw [hset, Finset.sum_filter, sumBelow_eq]

/-- The 0/1 cover with support `S`. -/
def coverVal (S : List ℕ) (i : ℕ) : ℤ := if i ∈ S then 1 else 0

/-- Boolean cover check: `1 ≤ a` and every row `j ∈ [a, b]` has row sum `1`. -/
def checkCover (a b : ℕ) (S : List ℕ) : Bool :=
  decide (1 ≤ a) && (List.range (b + 1)).all (fun j => !(decide (a ≤ j)) || decide (rowZ (coverVal S) j = 1))

theorem checkCover_sound (a b : ℕ) (S : List ℕ) (h : checkCover a b S = true) : CoverFeasible a b := by
  unfold checkCover at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨ha, hrows⟩ := h
  have ha' : 1 ≤ a := of_decide_eq_true ha
  refine ⟨fun i => (coverVal S i : ℝ), fun i _ _ => ?_, fun j hj1 hj2 => ?_⟩
  · show (0 : ℝ) ≤ (coverVal S i : ℝ)
    unfold coverVal
    split_ifs <;> norm_num
  · have hr := hrows j (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true] at hr
    have hrow : rowZ (coverVal S) j = 1 := by
      rcases hr with hr | hr
      · exfalso
        simp [hj1] at hr
      · exact of_decide_eq_true hr
    have hj0 : j ≠ 0 := by omega
    rw [← Int.cast_sum, divisorSum_eq _ _ hj0, hrow, Int.cast_one]

/-- The integer certificate with entries `Y`. -/
def certVal (Y : List (ℕ × ℤ)) (j : ℕ) : ℤ := (Y.lookup j).getD 0

/-- Boolean Farkas check: `1 ≤ a`, negative total on `[a, b]`, nonnegative columns `2 ≤ i ≤ b`. -/
def checkFarkas (a b : ℕ) (Y : List (ℕ × ℤ)) : Bool :=
  decide (1 ≤ a) && decide (sumBelow (fun j => if a ≤ j then certVal Y j else 0) (b + 1) < 0) &&
  (List.range (b + 1)).all (fun i => !(decide (2 ≤ i)) ||
    decide (0 ≤ sumBelow (fun j => if a ≤ j ∧ i ∣ j then certVal Y j else 0) (b + 1)))

theorem checkFarkas_sound (a b : ℕ) (Y : List (ℕ × ℤ)) (h : checkFarkas a b Y = true) :
    ¬ CoverFeasible a b := by
  unfold checkFarkas at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, hs⟩, hcol⟩ := h
  apply farkas_certificate a b (of_decide_eq_true ha) (fun j => (certVal Y j : ℝ))
  · rw [← Int.cast_sum, iccSum_eq]
    exact_mod_cast of_decide_eq_true hs
  · intro i h2 hib
    have hc := hcol i (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true] at hc
    rw [← Int.cast_sum, colSum_eq]
    rcases hc with hc | hc
    · exfalso
      simp [h2] at hc
    · exact_mod_cast of_decide_eq_true hc

/-- The 13 feasible patterns of V278 E2 / V279. -/
def smallPatterns : List (ℕ × ℕ) :=
  [(2,4),(2,5),(3,8),(3,9),(3,10),(3,11),(5,16),(5,17),(6,20),(9,32),(9,33),(9,34),(9,35)]

/-- One small cell: a cover if the cell is listed, a Farkas certificate otherwise. -/
def cellCheck (a b : ℕ) : Bool :=
  if (a, b) ∈ smallPatterns then checkCover a b ((smallCovers.lookup (a, b)).getD [])
  else checkFarkas a b ((smallCerts.lookup (a, b)).getD [])

theorem cellCheck_sound (a b : ℕ) (h : cellCheck a b = true) :
    CoverFeasible a b ↔ (a, b) ∈ smallPatterns := by
  unfold cellCheck at h
  split_ifs at h with hm
  · exact ⟨fun _ => hm, fun _ => checkCover_sound _ _ _ h⟩
  · exact ⟨fun hc => absurd hc (checkFarkas_sound _ _ _ h), fun hm' => absurd hm' hm⟩

/-- Kernel check of all 40 cells `2 ≤ a ≤ 9`, `4a − 4 ≤ b ≤ 4a`. -/
def smallCheck : Bool :=
  (List.range 10).all (fun a => !(decide (2 ≤ a)) ||
    (List.range (4 * a + 1)).all (fun b => !(decide (4 * a - 4 ≤ b)) || cellCheck a b))

theorem smallCheck_eq : smallCheck = true := by decide +kernel

/-- Small patterns (V281 PACKET `small_patterns`): for `2 ≤ a ≤ 9` and `4a − 4 ≤ b ≤ 4a`,
S(a, b) is feasible exactly at the 13 listed patterns. -/
theorem small_patterns (a b : ℕ) (ha : 2 ≤ a) (ha9 : a ≤ 9) (hlo : 4 * a - 4 ≤ b) (hhi : b ≤ 4 * a) : CoverFeasible a b ↔ (a, b) ∈ [(2,4),(2,5),(3,8),(3,9),(3,10),(3,11),(5,16),(5,17),(6,20),(9,32),(9,33),(9,34),(9,35)] := by
  have h := smallCheck_eq
  unfold smallCheck at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exfalso
    simp [ha] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · exfalso
    simp [hlo] at h2
  exact cellCheck_sound a b h2

end DesertTargetAudit.V281
