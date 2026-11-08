import Mathlib

/-!
# V287L: the θ-twisted noncoprime localization bound (L^θ)

Objects: V275's block `blk x w = Ico ⌈x⌉₊ ⌈w x⌉₊` (copied verbatim from
`research/candidates/v275-localization-bound/LocalizationBound.lean`, line 30, which copies
V265's), so `n ∈ blk x w ↔ x ≤ n < w x`; Mathlib's real-valued `ArithmeticFunction.vonMangoldt`;
`Nat.gcd`, `Real.sqrt`, `Real.log`; an arbitrary twist `θ : ℕ → ℝ` with `|θ n| ≤ 1`.

Main theorem `twisted_localization_bound` (x ≥ 2, w > 1, |θ| ≤ 1): the sum over the
noncoprime ordered pairs `m < n` of `blk x w` of `|θ m Λ m − θ n Λ n| · (√n − √m)/(m n)` is at
most V275's bound `(√w − 1)/√x · ((w − 1) L (1 + L) + w L)` with `L = log (w x)`.
Instances: `twisted_localization_bound_two` (w = 2), `twisted_localization_bound_four`
(w = 4), `twisted_localization_bound_one` (θ = 1: V275's `localization_bound` statement) and
`twisted_localization_bound_dirichlet` (θ n = χ n for a real Dirichlet character χ, with
`|χ a| ≤ 1` proved in `dirichlet_abs_le_one` from Mathlib's `DirichletCharacter.norm_le_one`).

Proof (V287 PACKET.md Addendum 1, C1): for a noncoprime pair,
`|θ m Λ m − θ n Λ n| ≤ |θ m Λ m| + |θ n Λ n| ≤ charge m n + charge n m`, because `|θ| ≤ 1`,
`Λ ≥ 0`, and a prime-power endpoint's least prime factor divides the other endpoint
(`abs_twisted_le_charge`, `abs_twisted_sub_le_charge`). The charge side contains no `θ`, so
V275's Steps 1–4 (`weight_le`, `pair_sum_le`, `product_sum_eq`, `card_dvd_le`,
`sum_vonMangoldt_le`, `sum_div_minFac_le`, `final_algebra`; copied verbatim) apply unchanged.
Multiplicativity of `θ` is not used.
-/

open Finset

namespace DesertTargetAudit.V287

/-- V275's block (itself V265's), verbatim. -/
noncomputable def blk (x w : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊

theorem mem_blk (x w : ℝ) (n : ℕ) : n ∈ blk x w ↔ x ≤ n ∧ (n : ℝ) < w * x := by
  simp only [blk, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

/-- The charge of the ordered pair `(a, b)`: `Λ a` if `minFac a ∣ b`, else `0`. -/
noncomputable def charge (a b : ℕ) : ℝ :=
  if a.minFac ∣ b then ArithmeticFunction.vonMangoldt a else 0

theorem charge_nonneg (a b : ℕ) : 0 ≤ charge a b := by
  unfold charge
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- A prime dividing a prime power is its least prime factor. -/
theorem eq_minFac_of_prime_dvd {r b : ℕ} (hb : IsPrimePow b) (hr : r.Prime) (hrb : r ∣ b) :
    r = b.minFac := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff b).1 hb
  rw [hp.pow_minFac hk.ne']
  exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrb)

/-- Step 0: if `a` is a prime power and `gcd a b > 1`, then `minFac a ∣ b`. -/
theorem minFac_dvd_of_gcd {a b : ℕ} (ha : IsPrimePow a) (hg : 1 < Nat.gcd a b) :
    a.minFac ∣ b := by
  have hr : (Nat.gcd a b).minFac.Prime := Nat.minFac_prime hg.ne'
  have hra : (Nat.gcd a b).minFac ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b)
  have hrb : (Nat.gcd a b).minFac ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b)
  rw [← eq_minFac_of_prime_dvd ha hr hra]
  exact hrb

theorem vonMangoldt_eq_zero {n : ℕ} (hn : ¬ IsPrimePow n) :
    ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_apply, if_neg hn]

/-- Twisted Step 2, one endpoint: if `gcd a b > 1` then `|θ a · Λ a| ≤ charge a b`. -/
theorem abs_twisted_le_charge (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ 1) {a b : ℕ}
    (hg : 1 < Nat.gcd a b) :
    |θ a * (ArithmeticFunction.vonMangoldt a : ℝ)| ≤ charge a b := by
  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  by_cases ha : IsPrimePow a
  · have h1 : charge a b = ArithmeticFunction.vonMangoldt a := by
      unfold charge
      rw [if_pos (minFac_dvd_of_gcd ha hg)]
    rw [h1]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hθ a)
  · rw [vonMangoldt_eq_zero ha, mul_zero]
    exact charge_nonneg a b

/-- Twisted Steps 0 and 2 (C1): for a noncoprime pair,
`|θ m Λ m − θ n Λ n| ≤ charge m n + charge n m`. -/
theorem abs_twisted_sub_le_charge (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ 1) {m n : ℕ}
    (hg : 1 < Nat.gcd m n) :
    |θ m * (ArithmeticFunction.vonMangoldt m : ℝ) - θ n * ArithmeticFunction.vonMangoldt n| ≤
      charge m n + charge n m := by
  have hg' : 1 < Nat.gcd n m := by rwa [Nat.gcd_comm]
  have h1 := abs_twisted_le_charge θ hθ hg
  have h2 := abs_twisted_le_charge θ hθ hg'
  have h3 : |θ m * (ArithmeticFunction.vonMangoldt m : ℝ) - θ n * ArithmeticFunction.vonMangoldt n| ≤
      |θ m * (ArithmeticFunction.vonMangoldt m : ℝ)| + |θ n * ArithmeticFunction.vonMangoldt n| := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_abs_self (θ m * (ArithmeticFunction.vonMangoldt m : ℝ)),
        neg_abs_le (θ n * (ArithmeticFunction.vonMangoldt n : ℝ))]
    · linarith [neg_abs_le (θ m * (ArithmeticFunction.vonMangoldt m : ℝ)),
        le_abs_self (θ n * (ArithmeticFunction.vonMangoldt n : ℝ))]
  linarith

/-- Step 1: the weight of a pair `m < n` of the block lies in `[0, (√w − 1)√x/x²]`. -/
theorem weight_le {x w : ℝ} (hx : 0 < x) {m n : ℕ} (hm : m ∈ blk x w) (hn : n ∈ blk x w)
    (hmn : m < n) :
    0 ≤ (Real.sqrt n - Real.sqrt m) / ((m : ℝ) * n) ∧
      (Real.sqrt n - Real.sqrt m) / ((m : ℝ) * n) ≤
        (Real.sqrt w - 1) * Real.sqrt x / (x * x) := by
  obtain ⟨hm1, -⟩ := (mem_blk x w m).1 hm
  obtain ⟨hn1, hn2⟩ := (mem_blk x w n).1 hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
  have hnum : 0 ≤ Real.sqrt n - Real.sqrt m := sub_nonneg.2 (Real.sqrt_le_sqrt hmn')
  have hxx : 0 < x * x := mul_pos hx hx
  have hden : x * x ≤ (m : ℝ) * n := mul_le_mul hm1 hn1 hx.le (by linarith)
  refine ⟨div_nonneg hnum (by positivity), ?_⟩
  have hnum2 : Real.sqrt n - Real.sqrt m ≤ (Real.sqrt w - 1) * Real.sqrt x := by
    have h1 : Real.sqrt n ≤ Real.sqrt (w * x) := Real.sqrt_le_sqrt hn2.le
    have h2 : Real.sqrt x ≤ Real.sqrt m := Real.sqrt_le_sqrt hm1
    have hw0 : 0 ≤ w := by
      by_contra h
      push_neg at h
      have : w * x < 0 := mul_neg_of_neg_of_pos h hx
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [Real.sqrt_mul hw0] at h1
    linarith
  calc (Real.sqrt n - Real.sqrt m) / ((m : ℝ) * n) ≤ (Real.sqrt n - Real.sqrt m) / (x * x) :=
        div_le_div_of_nonneg_left hnum hxx hden
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) := div_le_div_of_nonneg_right hnum2 hxx.le

/-- Steps 0–2 for one pair of the summation set, twisted. -/
theorem twisted_term_le (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ 1) {x w : ℝ} (hx : 0 < x)
    {q : ℕ × ℕ}
    (hq : q ∈ (blk x w ×ˢ blk x w).filter
      (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2)) :
    |θ q.1 * (ArithmeticFunction.vonMangoldt q.1 : ℝ) - θ q.2 * ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) ≤
      (Real.sqrt w - 1) * Real.sqrt x / (x * x) * (charge q.1 q.2 + charge q.2 q.1) := by
  rw [Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨h1, h2⟩, hlt, hg⟩ := hq
  obtain ⟨hw0, hw1⟩ := weight_le hx h1 h2 hlt
  have hA := abs_twisted_sub_le_charge θ hθ hg
  calc _ ≤ (charge q.1 q.2 + charge q.2 q.1) *
          ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) :=
        mul_le_mul_of_nonneg_right hA hw0
    _ ≤ (charge q.1 q.2 + charge q.2 q.1) * ((Real.sqrt w - 1) * Real.sqrt x / (x * x)) :=
        mul_le_mul_of_nonneg_left hw1 (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _))
    _ = _ := mul_comm _ _

/-- Step 2: the pair set and its swap are disjoint subsets of `I ×ˢ I`. -/
theorem pair_sum_le (I : Finset ℕ) (G : ℕ → ℕ → ℝ) (hG : ∀ a b, 0 ≤ G a b) :
    ∑ q ∈ (I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
        (G q.1 q.2 + G q.2 q.1) ≤ ∑ q ∈ I ×ˢ I, G q.1 q.2 := by
  have hinj : Set.InjOn Prod.swap
      (((I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := Prod.swap_injective.injOn
  have hswap : ∑ q ∈ (I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
        G q.2 q.1 =
      ∑ q ∈ ((I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2)).image
        Prod.swap, G q.1 q.2 := by
    rw [Finset.sum_image hinj]
    rfl
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [Finset.mem_union] at hq
      rcases hq with hq | hq
      · exact Finset.mem_of_mem_filter q hq
      · rw [Finset.mem_image] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        have := Finset.mem_of_mem_filter r hr
        rw [Finset.mem_product] at this ⊢
        exact ⟨this.2, this.1⟩
    · exact fun q _ _ => hG _ _
  · rw [Finset.disjoint_left]
    intro q hq hq'
    rw [Finset.mem_image] at hq'
    obtain ⟨r, hr, rfl⟩ := hq'
    rw [Finset.mem_filter] at hq hr
    have h1 : r.2 < r.1 := hq.2.1
    have h2 : r.1 < r.2 := hr.2.1
    omega

/-- Step 2: the full charge sum is `Σ_a Λ a · #{b ∈ I : minFac a ∣ b}`. -/
theorem product_sum_eq (I : Finset ℕ) :
    ∑ q ∈ I ×ˢ I, charge q.1 q.2 =
      ∑ a ∈ I, ArithmeticFunction.vonMangoldt a *
        ((I.filter (fun b => a.minFac ∣ b)).card : ℝ) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold charge
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Step 3: the multiples of `p` in the block number at most `(w − 1)x/p + 1`. -/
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

/-- V265's block-size bound (same statement and proof as V265 `card_blk_le`). -/
theorem card_blk_le (y w : ℝ) (hy : 0 ≤ y) (hw : 1 ≤ w) :
    ((blk y w).card : ℝ) ≤ (w - 1) * y + 1 := by
  have hle : ⌈y⌉₊ ≤ ⌈w * y⌉₊ := Nat.ceil_mono (by nlinarith)
  rw [blk, Nat.card_Ico, Nat.cast_sub hle]
  have h1 := Nat.le_ceil y
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ w * y by nlinarith)
  nlinarith

/-- Step 4a: `Σ_{a ∈ blk x w} Λ a ≤ w x log (w x)`. -/
theorem sum_vonMangoldt_le {x w : ℝ} (hx : 1 ≤ x) (hw : 1 ≤ w) :
    ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a ≤ w * x * Real.log (w * x) := by
  have hL : 0 ≤ Real.log (w * x) := Real.log_nonneg (by nlinarith)
  calc ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a ≤ ∑ a ∈ blk x w, Real.log (w * x) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨h1, h2⟩ := (mem_blk x w a).1 ha
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) h2.le)
    _ = (blk x w).card * Real.log (w * x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ w * x * Real.log (w * x) := by
        apply mul_le_mul_of_nonneg_right _ hL
        have := card_blk_le x w (by linarith) hw
        linarith

/-- Step 4b, one fibre: the prime powers `a ∈ I` with `minFac a = p` contribute at most
`log M` to `Σ Λ a`, when every element of `I` is at most `M`. -/
theorem sum_fiber_le (I : Finset ℕ) {M p : ℕ} (hM : 0 < M) (hMI : ∀ a ∈ I, a ≤ M) :
    ∑ a ∈ I.filter (fun a => a.minFac = p), ArithmeticFunction.vonMangoldt a ≤ Real.log M := by
  have h1 : ∑ a ∈ I.filter (fun a => a.minFac = p), ArithmeticFunction.vonMangoldt a =
      ∑ a ∈ (I.filter (fun a => a.minFac = p)).filter IsPrimePow,
        ArithmeticFunction.vonMangoldt a := by
    refine (Finset.sum_filter_of_ne fun a _ h => ?_).symm
    by_contra hn
    exact h (vonMangoldt_eq_zero hn)
  have h2 : ∑ a ∈ (I.filter (fun a => a.minFac = p)).filter IsPrimePow,
        ArithmeticFunction.vonMangoldt a =
      ∑ a ∈ (I.filter (fun a => a.minFac = p)).filter IsPrimePow, Real.log p := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter, Finset.mem_filter] at ha
    rw [ArithmeticFunction.vonMangoldt_apply, if_pos ha.2, ha.1.2]
  rw [h1, h2, Finset.sum_const, nsmul_eq_mul]
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have : Real.log p = 0 := by
      interval_cases p <;> simp
    rw [this, mul_zero]
    exact hlogM
  · have hsub : (I.filter (fun a => a.minFac = p)).filter IsPrimePow ⊆
        (Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k) := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_filter] at ha
      obtain ⟨⟨haI, hap⟩, hpp⟩ := ha
      have haM := hMI a haI
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      rw [hq.pow_minFac hk.ne'] at hap
      rw [hap] at haM
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_Icc.2 ⟨hk, Nat.le_log_of_pow_le hp haM⟩, by rw [hap]⟩
    have hcard : ((I.filter (fun a => a.minFac = p)).filter IsPrimePow).card ≤ Nat.log p M := by
      calc _ ≤ ((Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.log p M)).card := Finset.card_image_le
        _ = Nat.log p M := by simp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hpos : (0 : ℝ) < (p : ℝ) ^ (Nat.log p M) := by positivity
    have hpow : ((p ^ (Nat.log p M) : ℕ) : ℝ) ≤ M := by
      exact_mod_cast Nat.pow_log_le_self p hM.ne'
    push_cast at hpow
    calc (((I.filter (fun a => a.minFac = p)).filter IsPrimePow).card : ℝ) * Real.log p
        ≤ (Nat.log p M : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg hp1)
      _ = Real.log ((p : ℝ) ^ (Nat.log p M)) := (Real.log_pow _ _).symm
      _ ≤ Real.log M := Real.log_le_log hpos hpow

/-- Step 4b: `Σ_{a ∈ I} Λ a / minFac a ≤ log M (1 + log M)` when `I ⊆ [1, M]`. -/
theorem sum_div_minFac_le (I : Finset ℕ) {M : ℕ} (hM : 0 < M) (hMI : ∀ a ∈ I, a ≤ M)
    (hI : ∀ a ∈ I, 0 < a) :
    ∑ a ∈ I, ArithmeticFunction.vonMangoldt a / a.minFac ≤
      Real.log M * (1 + Real.log M) := by
  have hmaps : ∀ a ∈ I, a.minFac ∈ Finset.Icc 1 M := fun a ha =>
    Finset.mem_Icc.2 ⟨Nat.minFac_pos a, (Nat.minFac_le (hI a ha)).trans (hMI a ha)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hL : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  calc ∑ p ∈ Finset.Icc 1 M, ∑ a ∈ I with a.minFac = p,
        ArithmeticFunction.vonMangoldt a / a.minFac
      ≤ ∑ p ∈ Finset.Icc 1 M, Real.log M * ((p : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 : ∑ a ∈ I with a.minFac = p, ArithmeticFunction.vonMangoldt a / a.minFac =
            (∑ a ∈ I with a.minFac = p, ArithmeticFunction.vonMangoldt a) * ((p : ℝ))⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.1 ha).2, div_eq_mul_inv]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (sum_fiber_le I hM hMI) (by positivity)
    _ = Real.log M * (harmonic M : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ Real.log M * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) hL

/-- Final algebra: `(k √x/x²)((w−1) x A + w x B) = (k/√x)((w−1) A + w B)`. -/
theorem final_algebra (x s k A B w : ℝ) (hs : 0 < s) (hsx : s * s = x) :
    k * s / (x * x) * ((w - 1) * x * A + w * x * B) = k / s * ((w - 1) * A + w * B) := by
  subst hsx
  field_simp

/-- The θ-twisted noncoprime localization bound (L^θ) (PACKET.json `exact_statement`). -/
theorem twisted_localization_bound (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ 1) (x w : ℝ) (hx : 2 ≤ x)
    (hw : 1 < w) :
    ∑ q ∈ (blk x w ×ˢ blk x w).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
      |θ q.1 * (ArithmeticFunction.vonMangoldt q.1 : ℝ) - θ q.2 * ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) ≤
    (Real.sqrt w - 1) / Real.sqrt x *
      ((w - 1) * Real.log (w * x) * (1 + Real.log (w * x)) + w * Real.log (w * x)) := by
  have hx0 : 0 < x := by linarith
  have hwx : 2 < w * x := by nlinarith
  have hL0 : 0 ≤ Real.log (w * x) := Real.log_nonneg (by linarith)
  have hsw : 1 ≤ Real.sqrt w := by
    have h := Real.sqrt_le_sqrt hw.le
    rwa [Real.sqrt_one] at h
  have hc0 : 0 ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) :=
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg x)) (mul_self_nonneg x)
  -- M = ⌈w x⌉₊ − 1 bounds the block from above.
  have hceil : 2 < ⌈w * x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hwx)
  have hM : 0 < ⌈w * x⌉₊ - 1 := by omega
  have hMI : ∀ a ∈ blk x w, a ≤ ⌈w * x⌉₊ - 1 := by
    intro a ha
    rw [blk, Finset.mem_Ico] at ha
    omega
  have hI : ∀ a ∈ blk x w, 0 < a := by
    intro a ha
    have h := ((mem_blk x w a).1 ha).1
    have : (0 : ℝ) < a := by linarith
    exact_mod_cast this
  have hlogM : Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) ≤ Real.log (w * x) := by
    have h1 : (⌈w * x⌉₊ - 1) + 1 = ⌈w * x⌉₊ := by omega
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ w * x by linarith)
    rw [← h1] at h2
    push_cast at h2
    have h3 : (0 : ℝ) < ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hM
    exact Real.log_le_log h3 (by linarith)
  have hlogM0 : 0 ≤ Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hM)
  have h4b : ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a / a.minFac ≤
      Real.log (w * x) * (1 + Real.log (w * x)) :=
    (sum_div_minFac_le (blk x w) hM hMI hI).trans
      (mul_le_mul hlogM (by linarith) (by linarith) hL0)
  have h4a := sum_vonMangoldt_le (by linarith : (1 : ℝ) ≤ x) hw.le
  have hw1x : 0 ≤ (w - 1) * x := mul_nonneg (by linarith) hx0.le
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc _ ≤ ∑ q ∈ (blk x w ×ˢ blk x w).filter
          (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
          (Real.sqrt w - 1) * Real.sqrt x / (x * x) * (charge q.1 q.2 + charge q.2 q.1) :=
        Finset.sum_le_sum fun q hq => twisted_term_le θ hθ hx0 hq
    _ = (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ q ∈ (blk x w ×ˢ blk x w).filter
            (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
            (charge q.1 q.2 + charge q.2 q.1) := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ q ∈ blk x w ×ˢ blk x w, charge q.1 q.2 :=
        mul_le_mul_of_nonneg_left (pair_sum_le _ charge charge_nonneg) hc0
    _ = (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a *
            (((blk x w).filter (fun b => a.minFac ∣ b)).card : ℝ) := by rw [product_sum_eq]
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a * ((w - 1) * x / a.minFac + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hc0
        exact mul_le_mul_of_nonneg_left (card_dvd_le hx0.le hw.le (Nat.minFac_pos a))
          ArithmeticFunction.vonMangoldt_nonneg
    _ = (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ((w - 1) * x * ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a / a.minFac +
            ∑ a ∈ blk x w, ArithmeticFunction.vonMangoldt a) := by
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (Real.sqrt w - 1) * Real.sqrt x / (x * x) *
          ((w - 1) * x * (Real.log (w * x) * (1 + Real.log (w * x))) +
            w * x * Real.log (w * x)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h4b hw1x) h4a) hc0
    _ = (Real.sqrt w - 1) / Real.sqrt x *
          ((w - 1) * (Real.log (w * x) * (1 + Real.log (w * x))) + w * Real.log (w * x)) :=
        final_algebra x (Real.sqrt x) _ _ _ w (Real.sqrt_pos.2 hx0) hsx
    _ = _ := by ring

/-- (L^θ) at `w = 2` (block A of V265), any `x ≥ 2`, any `θ` with `|θ| ≤ 1`. -/
theorem twisted_localization_bound_two (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ 1) (x : ℝ)
    (hx : 2 ≤ x) :
    ∑ q ∈ (blk x 2 ×ˢ blk x 2).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
      |θ q.1 * (ArithmeticFunction.vonMangoldt q.1 : ℝ) - θ q.2 * ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) ≤
    (Real.sqrt 2 - 1) / Real.sqrt x *
      ((2 - 1) * Real.log (2 * x) * (1 + Real.log (2 * x)) + 2 * Real.log (2 * x)) :=
  twisted_localization_bound θ hθ x 2 hx (by norm_num)

/-- (L^θ) at `w = 4` (block U of V265), any `x ≥ 2`, any `θ` with `|θ| ≤ 1`. -/
theorem twisted_localization_bound_four (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ 1) (x : ℝ)
    (hx : 2 ≤ x) :
    ∑ q ∈ (blk x 4 ×ˢ blk x 4).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
      |θ q.1 * (ArithmeticFunction.vonMangoldt q.1 : ℝ) - θ q.2 * ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) ≤
    (Real.sqrt 4 - 1) / Real.sqrt x *
      ((4 - 1) * Real.log (4 * x) * (1 + Real.log (4 * x)) + 4 * Real.log (4 * x)) :=
  twisted_localization_bound θ hθ x 4 hx (by norm_num)

/-- (L^θ) at `θ = 1`: V275's `localization_bound` statement, verbatim (over this unit's `blk`,
a verbatim copy of V275's). -/
theorem twisted_localization_bound_one (x w : ℝ) (hx : 2 ≤ x) (hw : 1 < w) :
    ∑ q ∈ (blk x w ×ˢ blk x w).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
      |(ArithmeticFunction.vonMangoldt q.1 : ℝ) - ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) ≤
    (Real.sqrt w - 1) / Real.sqrt x *
      ((w - 1) * Real.log (w * x) * (1 + Real.log (w * x)) + w * Real.log (w * x)) := by
  have h := twisted_localization_bound (fun _ => 1) (fun _ => by rw [abs_one]) x w hx hw
  simpa only [one_mul] using h

/-- A real-valued Dirichlet character has `|χ a| ≤ 1` (Mathlib's `norm_le_one`, `‖·‖ = |·|`). -/
theorem dirichlet_abs_le_one {N : ℕ} (χ : DirichletCharacter ℝ N) (a : ZMod N) :
    |χ a| ≤ 1 := by
  have h := χ.norm_le_one a
  rwa [Real.norm_eq_abs] at h

/-- (L^θ) for a real Dirichlet character `χ` mod `N`, `θ n = χ (n : ZMod N)` (e.g. the
Kronecker symbols `(d/·)` of the window LP); `|χ| ≤ 1` is proved, not assumed. -/
theorem twisted_localization_bound_dirichlet {N : ℕ} (χ : DirichletCharacter ℝ N) (x w : ℝ)
    (hx : 2 ≤ x) (hw : 1 < w) :
    ∑ q ∈ (blk x w ×ˢ blk x w).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2),
      |χ (q.1 : ZMod N) * (ArithmeticFunction.vonMangoldt q.1 : ℝ) -
          χ (q.2 : ZMod N) * ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt q.2 - Real.sqrt q.1) / ((q.1 : ℝ) * q.2)) ≤
    (Real.sqrt w - 1) / Real.sqrt x *
      ((w - 1) * Real.log (w * x) * (1 + Real.log (w * x)) + w * Real.log (w * x)) :=
  twisted_localization_bound (fun n => χ (n : ZMod N)) (fun _ => dirichlet_abs_le_one χ _) x w
    hx hw

end DesertTargetAudit.V287
