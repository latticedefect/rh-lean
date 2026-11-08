import EndpointMass

/-!
# V291 coefficient expansion and exact divisor-row identities

Development proof source preserving real block endpoints and the original
box/W hypotheses. The quantitative E/D bounds are in EndpointBounds. Independent
intended-object review and acceptance remain separate from development builds.
-/

open Finset

namespace DesertTargetAudit.V291

open DesertTargetAudit.V287

noncomputable def endpointCoeff (x w : ℝ) (n : ℕ) : ℝ :=
  if n ∈ DesertTargetAudit.V287.blk x w then
    ∑ m ∈ (DesertTargetAudit.V287.blk x w).filter
      (fun m => m ≠ n ∧ 1 < Nat.gcd m n),
      |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m)
  else 0

noncomputable def windowN (x : ℝ) : ℕ := ⌈4 * x⌉₊ - 1

noncomputable def lowerPrimes (x : ℝ) : Finset ℕ :=
  (DesertTargetAudit.V287.blk x 2).filter Nat.Prime

noncomputable def primeDeficit (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ lowerPrimes x, (Real.log p - g p)

theorem endpointCoeff_eq_zero_of_not_mem {x w : ℝ} {n : ℕ}
    (hn : n ∉ blk x w) : endpointCoeff x w n = 0 := by
  simp only [endpointCoeff, if_neg hn]

theorem endpointCoeff_nonneg (x w : ℝ) (n : ℕ) :
    0 ≤ endpointCoeff x w n := by
  unfold endpointCoeff
  split_ifs
  · exact Finset.sum_nonneg fun m _ => div_nonneg (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))
  · exact le_rfl

/-- The incident absolute weight splits into its two possible orientations. -/
private theorem incident_weight_split (m n : ℕ) :
    (if m ≠ n ∧ 1 < Nat.gcd m n then
        |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) else 0) =
      (if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m else 0) +
      (if m < n ∧ 1 < Nat.gcd m n then V288.pairWeight m n else 0) := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have hroot : Real.sqrt m ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast hmn.le)
    by_cases hg : 1 < Nat.gcd m n
    · simp [hmn, hmn.ne, not_lt_of_ge hmn.le, hg, V288.pairWeight,
        abs_of_nonpos (sub_nonpos.2 hroot)]; ring
    · simp [hmn, hmn.ne, not_lt_of_ge hmn.le, hg]
  · simp
  · have hroot : Real.sqrt n ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnm.le)
    by_cases hg : 1 < Nat.gcd m n
    · have hg' : 1 < Nat.gcd n m := by rwa [Nat.gcd_comm]
      simp [hnm, hnm.ne', not_lt_of_ge hnm.le, hg, hg', V288.pairWeight,
        abs_of_nonneg (sub_nonneg.2 hroot)]
    · have hg' : ¬ 1 < Nat.gcd n m := by rwa [Nat.gcd_comm]
      simp [hnm, hnm.ne', not_lt_of_ge hnm.le, hg, hg']

/-- Each unordered edge contributes once at each endpoint, with no factor two.
The finite identity itself needs no restriction on the real block parameters. -/
theorem endpointMass_eq_sum_endpointCoeff (g : ℕ → ℝ) (x w : ℝ) :
    V288.endpointMass g x w = ∑ n ∈ blk x w, endpointCoeff x w n * g n := by
  classical
  have hcoeff (n : ℕ) (hn : n ∈ blk x w) :
      endpointCoeff x w n * g n =
        ∑ m ∈ blk x w,
          ((if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m * g n else 0) +
           (if m < n ∧ 1 < Nat.gcd m n then V288.pairWeight m n * g n else 0)) := by
    rw [endpointCoeff, if_pos hn, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc
      (if m ≠ n ∧ 1 < Nat.gcd m n then
          |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) * g n else 0) =
          (if m ≠ n ∧ 1 < Nat.gcd m n then
            |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m) else 0) * g n := by
        split_ifs <;> simp
      _ = ((if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m else 0) +
          (if m < n ∧ 1 < Nat.gcd m n then V288.pairWeight m n else 0)) * g n := by
        rw [incident_weight_split]
      _ = _ := by split_ifs <;> ring
  have hswap :
      (∑ n ∈ blk x w, ∑ m ∈ blk x w,
        if m < n ∧ 1 < Nat.gcd m n then V288.pairWeight m n * g n else 0) =
      ∑ n ∈ blk x w, ∑ m ∈ blk x w,
        if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m * g m else 0 := by
    rw [Finset.sum_comm]
  symm
  calc
    (∑ n ∈ blk x w, endpointCoeff x w n * g n) =
        ∑ n ∈ blk x w, ∑ m ∈ blk x w,
          ((if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m * g n else 0) +
           (if m < n ∧ 1 < Nat.gcd m n then V288.pairWeight m n * g n else 0)) :=
      Finset.sum_congr rfl hcoeff
    _ = (∑ n ∈ blk x w, ∑ m ∈ blk x w,
          if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m * g n else 0) +
        (∑ n ∈ blk x w, ∑ m ∈ blk x w,
          if n < m ∧ 1 < Nat.gcd n m then V288.pairWeight n m * g m else 0) := by
      simp only [Finset.sum_add_distrib]
      rw [hswap]
    _ = V288.endpointMass g x w := by
      unfold V288.endpointMass V288.edgeSet
      rw [Finset.sum_filter, Finset.sum_product]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      dsimp only
      split_ifs <;> ring

/-- Lower count for multiples in a literal real half-open interval.
This uses an injection from the quotient interval, not finite enumeration. -/
theorem multiples_interval_card_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {p : ℕ} (hp : 0 < p) :
    (b - a) / p - 1 ≤
      (((Finset.Ico ⌈a⌉₊ ⌈b⌉₊).filter (fun m => p ∣ m)).card : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hcard : (Finset.Ico ⌈a / p⌉₊ ⌈b / p⌉₊).card ≤
      ((Finset.Ico ⌈a⌉₊ ⌈b⌉₊).filter (fun m => p ∣ m)).card := by
    apply Finset.card_le_card_of_injOn (fun k => p * k)
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil] at hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p k⟩
      · have h := (div_le_iff₀ hp').1 hk.1
        push_cast
        nlinarith
      · have h := (lt_div_iff₀ hp').1 hk.2
        push_cast
        nlinarith
    · intro k hk l hl hkl
      have h := congrArg (fun j : ℕ => j / p) hkl
      change p * k / p = p * l / p at h
      rw [Nat.mul_div_cancel_left k hp, Nat.mul_div_cancel_left l hp] at h
      exact h
  have hquot : a / p ≤ b / p := div_le_div_of_nonneg_right hab hp'.le
  have hA := Nat.ceil_lt_add_one (div_nonneg ha hp'.le)
  have hB := Nat.le_ceil (b / p)
  rw [Nat.card_Ico] at hcard
  have hc : ((⌈b / p⌉₊ - ⌈a / p⌉₊ : ℕ) : ℝ) ≤
      (((Finset.Ico ⌈a⌉₊ ⌈b⌉₊).filter (fun m => p ∣ m)).card : ℝ) := by
    exact_mod_cast hcard
  rw [Nat.cast_sub (Nat.ceil_mono hquot)] at hc
  have hdiv : (b - a) / p = b / p - a / p := by ring
  rw [hdiv]
  linarith

/-- The least-prime-factor bounds used in both remote quarters. All composites,
including proper prime powers, are covered by the single nonprimality premise. -/
theorem composite_minFac_scale {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk x 2) (hnp : ¬ Nat.Prime n) :
    2 ≤ n.minFac ∧ (n.minFac : ℝ) ^ 2 ≤ n ∧ 8 * (n.minFac : ℝ) ≤ x := by
  obtain ⟨hnx, hn2x⟩ := (mem_blk x 2 n).1 hn
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq : (n.minFac : ℝ) ^ 2 ≤ n := by
    exact_mod_cast (Nat.minFac_sq_le_self (by omega) hnp)
  have hp0 : (0 : ℝ) < n.minFac := by exact_mod_cast hp.pos
  refine ⟨hp.two_le, hsq, ?_⟩
  by_contra h
  push_neg at h
  have hp16 : 16 < (n.minFac : ℝ) := by linarith
  have hmul := mul_pos (sub_pos.2 hp16) hp0
  nlinarith

/-- Any real quarter interval of length x/4 has the required multiple count
once the separately proved scale condition 8p ≤ x is inserted. -/
theorem quarter_multiples_card_lower {a b x : ℝ} (ha : 0 ≤ a)
    (hab : b - a = x / 4) {p : ℕ} (hp : 0 < p) (hpx : 8 * (p : ℝ) ≤ x) :
    x / (8 * p) ≤
      (((Finset.Ico ⌈a⌉₊ ⌈b⌉₊).filter (fun m => p ∣ m)).card : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hx : 0 ≤ x := by linarith
  have hab' : a ≤ b := by linarith
  have hc := multiples_interval_card_lower ha hab' hp
  rw [hab] at hc
  have h1 : 1 ≤ x / (8 * p) := (le_div_iff₀ (by positivity)).2 (by simpa using hpx)
  have heq : (x / 4) / p = 2 * (x / (8 * p)) := by
    field_simp; ring
  rw [heq] at hc
  linarith

/-- The exact natural endpoint is tied to the original real endpoint. -/
theorem windowN_add_one {x : ℝ} (hx : 128 ≤ x) :
    windowN x + 1 = ⌈4 * x⌉₊ := by
  have hc : 0 < ⌈4 * x⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  unfold windowN
  omega

theorem two_le_windowN {x : ℝ} (hx : 128 ≤ x) : 2 ≤ windowN x := by
  have hc : 2 < ⌈4 * x⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  unfold windowN
  omega

theorem windowN_bound_of_lt {x : ℝ} {n : ℕ} (hn : (n : ℝ) < 4 * x) :
    n ≤ windowN x := by
  have hc : n < ⌈4 * x⌉₊ := Nat.lt_ceil.2 hn
  unfold windowN
  omega

/-- Every integer in B is in the actual natural divisor-row window Y. -/
theorem upper_block_mem_row {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ blk (2 * x) 2) :
    (windowN x + 1) / 2 ≤ n ∧ n ≤ windowN x := by
  obtain ⟨hlo, hhi⟩ := (mem_blk (2 * x) 2 n).1 hn
  have hc : ⌈4 * x⌉₊ ≤ 2 * n := by
    rw [Nat.ceil_le]
    push_cast
    linarith
  have heq := windowN_add_one hx
  constructor
  · omega
  · exact windowN_bound_of_lt (by linarith)

theorem twice_lower_mem_upper {x : ℝ} {p : ℕ} (hp : p ∈ lowerPrimes x) :
    2 * p ∈ blk (2 * x) 2 := by
  have h := (mem_blk x 2 p).1 (Finset.mem_filter.1 hp).1
  rw [mem_blk]
  push_cast
  constructor <;> linarith

theorem lower_prime_gt_two {x : ℝ} (hx : 128 ≤ x) {p : ℕ}
    (hp : p ∈ lowerPrimes x) : 2 < p := by
  have h := ((mem_blk x 2 p).1 (Finset.mem_filter.1 hp).1).1
  exact_mod_cast (show (2 : ℝ) < p by linarith)

/-- Explicit divisor enumeration; no squarefree simplification is substituted
for the actual Nat.divisors object. -/
theorem divisors_two_mul_prime {p : ℕ} (hp : Nat.Prime p) :
    Nat.divisors (2 * p) = {1, 2, p, 2 * p} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  have hnonzero : 2 * p ≠ 0 := Nat.mul_ne_zero (by decide) hp.ne_zero
  constructor
  · rintro ⟨hd, _⟩
    by_cases h2 : 2 ∣ d
    · obtain ⟨r, rfl⟩ := h2
      obtain ⟨k, hk⟩ := hd
      have hr : r ∣ p := ⟨k, by nlinarith [hk]⟩
      rcases hp.eq_one_or_self_of_dvd r hr with hr | hr
      · exact Or.inr (Or.inl (by simp [hr]))
      · exact Or.inr (Or.inr (Or.inr (by rw [hr])))
    · obtain ⟨k, hk⟩ := hd
      have hdk : 2 ∣ d * k := by rw [← hk]; exact dvd_mul_right 2 p
      rcases (Nat.prime_two.dvd_mul).1 hdk with h2d | h2k
      · exact False.elim (h2 h2d)
      · obtain ⟨r, rfl⟩ := h2k
        have hd' : d ∣ p := ⟨r, by nlinarith [hk]⟩
        rcases hp.eq_one_or_self_of_dvd d hd' with hd1 | hdp
        · exact Or.inl hd1
        · exact Or.inr (Or.inr (Or.inl hdp))
  · intro hd
    refine ⟨?_, hnonzero⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_refl _

theorem box_one_eq_zero {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n) : g 1 = 0 := by
  have hN := two_le_windowN hx
  have hlo := hg0 1 (by omega) (by omega)
  have hhi := hgB 1 (by omega) (by omega)
  norm_num at hhi
  exact le_antisymm hhi hlo

/-- The W row at 2p gives the original common offset, at every real x ≥ 128. -/
theorem twice_prime_row {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    {p : ℕ} (hp : p ∈ lowerPrimes x) :
    g (2 * p) = Real.log p - g p + (Real.log 2 - g 2) := by
  have hprime : Nat.Prime p := (Finset.mem_filter.1 hp).2
  have hp2 := lower_prime_gt_two hx hp
  have hrow := upper_block_mem_row hx (twice_lower_mem_upper hp)
  have hW2 := hW (2 * p) hrow.1 hrow.2
  have h1 := box_one_eq_zero hx g hg0 hgB
  have hd : (∑ d ∈ Nat.divisors (2 * p), g d) =
      g 1 + g 2 + g p + g (2 * p) := by
    rw [divisors_two_mul_prime hprime]
    simp [show 1 ≠ p by omega, show 1 ≠ 2 * p by omega,
      show 2 ≠ p by omega, show 2 ≠ 2 * p by omega,
      show p ≠ 2 * p by omega, add_assoc]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hlog : Real.log ((2 * p : ℕ) : ℝ) = Real.log 2 + Real.log p := by
    push_cast
    exact Real.log_mul (by norm_num) hp0
  rw [hd, h1, hlog] at hW2
  linarith

/-- Exact total deficit plus common offset, before the missing E estimate. -/
theorem joint_deficit_eq_twice_sum {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ windowN x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ windowN x → g n ≤ Real.log n)
    (hW : ∀ m, (windowN x + 1) / 2 ≤ m → m ≤ windowN x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    primeDeficit x g + ((lowerPrimes x).card : ℝ) * (Real.log 2 - g 2) =
      ∑ p ∈ lowerPrimes x, g (2 * p) := by
  calc
    _ = ∑ p ∈ lowerPrimes x, (Real.log p - g p + (Real.log 2 - g 2)) := by
      simp only [primeDeficit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun p hp => (twice_prime_row hx g hg0 hgB hW hp).symm

end DesertTargetAudit.V291
