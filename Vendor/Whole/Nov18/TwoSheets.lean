-- VENDORED from intake/raw/plans_2026-11-18/hamming_hodge/TwoSheets.lean@9b95956d5 (whole file, sealed as it is; source sha256 6f9ee50628b311b643e0f696daa5ae32bab724ecf36def52c4eef9f6ae2141f9): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Theorems.Thm_RH_AttackCurves_eis_multiplier_sign
import Vendor.Whole.Nov18.CodeHodge
import Vendor.Whole.Nov17.LeechLock

/-!
# Two sheets under one code: the swap that turns the Golay sheet into the Leech lattice

For a binary code `C` of length `n`, read as a set of supports `Finset (Fin n)`, three sets of integer vectors:
* `sheet0 C`: the vectors `y` whose odd coordinates form a word of `C` and whose sum is `0 mod 4`;
* `sheetA C`: the same with sum `2 mod 4`; `sheet0 ∪ sheetA` is Construction A of `C` (norm `Σ yᵢ²/2`);
* `sheetB C`: the vectors `x` with every coordinate odd, the coordinates `≡ 3 mod 4` a word of `C`, sum `4 mod 8`
  (norm `Σ xᵢ²/8`, so `sheet0` sits in it as `x = 2y`); `sheet0 ∪ sheetB` is the Leech construction when `C` is Golay.

The two second sheets differ in two ways, proved here for every doubly-even code:
* parity: `sheetA` is always even (`sheetA_sq_sum`); `sheetB` has `Σ xᵢ² ≡ n + 8 (mod 16)`, so it is even exactly when
  `n/8` is odd (`sheetB_even_iff`), which is the sign of the frozen rung multiplier: `sheetB` is even exactly at the
  rungs `D = 8m` where `eisMult m` is negative on the whole line (`sheetB_even_iff_rung_negative`);
* roots (norm 2): `sheetA` always has the roots `2eᵢ` (`sheetA_root`); `sheet0` has none when `C` has no word of weight
  4 (`sheet0_rootless`); `sheetB` has none when `n > 16` (`sheetB_rootless`).
The codes, checked by the kernel: the extended quadratic-residue code mod 23 is the Golay code (doubly even, weights
`1, 759, 2576, 759, 1`, no word of weight 4: `golay_weights`), and the one mod 7 is the code of the sealed cube
characters `CodeHodge.codeMat 3` up to a relabelling of the 8 coordinates (`qr7_eq_cube`). So at `p = 23`
(`golay_swap`): `sheet0 ∪ sheetB` is even and rootless, `sheet0 ∪ sheetA` has roots; at `p = 7` (`hamming_swap`):
both second sheets and `sheet0` have roots.

The door (§6): `golayShell n` counts the vectors of norm `2n` of the Golay pair `sheet0 ∪ sheetB`; `golayShell 0 = 1`,
`golayShell 1 = 0`. A level-one weight-12 modular form with these `q`-coefficients is the sealed
`RH.LeechLock.ThetaLeech = E₁₂ − (65520/691)Δ`, its `L`-series is `ZLeech`, its shells are `(65520/691)(σ₁₁(n) − τ(n))`
(`golay_theta_eq_leech`; `golayShell_two`: 196560), and `RiemannHypothesis ↔ GolayLockSumOnLine Θ`
(`riemannHypothesis_iff_golayLock`, through the sealed `riemannHypothesis_iff_leechLockSum`). The one input,
`GolayThetaModular` (the pair's theta series is such a form), is cited, not proved here.

On the proof path: the code basis of the sealed `CodeHodge` door lives on the cube (`RM(1, m)`, length `2^m`); this
file places that cube code at `p = 7` of the quadratic-residue family whose `p = 23` member is Golay, states the sheet
swap that separates the two rungs, with the rung sign the frozen `eis_multiplier_sign` carries, and makes the Golay
pair the lattice side of the Leech lock door.
-/

namespace RH.TwoSheets

open Finset

variable {n : ℕ}

/-! ## 1. The sheets -/

/-- Construction A's first sheet: odd coordinates a codeword, sum `0 mod 4` (norm `Σ yᵢ²/2`). On the sheet route: the
sheet both lattices share. -/
def sheet0 (C : Set (Finset (Fin n))) : Set (Fin n → ℤ) :=
  {y | univ.filter (fun i => Odd (y i)) ∈ C ∧ (∑ i, y i) % 4 = 0}

/-- Construction A's second sheet: odd coordinates a codeword, sum `2 mod 4`. On the sheet route: the second sheet of
Construction A, the one the swap replaces. -/
def sheetA (C : Set (Finset (Fin n))) : Set (Fin n → ℤ) :=
  {y | univ.filter (fun i => Odd (y i)) ∈ C ∧ (∑ i, y i) % 4 = 2}

/-- The odd sheet: all coordinates odd, those `≡ 3 mod 4` a codeword, sum `4 mod 8` (norm `Σ xᵢ²/8`). On the sheet
route: the second sheet the swap puts in. -/
def sheetB (C : Set (Finset (Fin n))) : Set (Fin n → ℤ) :=
  {x | (∀ i, Odd (x i)) ∧ univ.filter (fun i => x i % 4 = 3) ∈ C ∧ (∑ i, x i) % 8 = 4}

/-- A code is doubly even when every word has weight divisible by 4. On the sheet route: the hypothesis under which
all three sheets have integral norms. -/
def DoublyEven (C : Set (Finset (Fin n))) : Prop := ∀ c ∈ C, c.card % 4 = 0

/-! ## 2. Parity -/

theorem sq_emod_four_of_odd {v : ℤ} (h : Odd v) : v ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := h
  have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  rw [this]; omega

theorem sq_emod_four_of_even {v : ℤ} (h : Even v) : v ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := h
  have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  rw [this]; omega

/-- The sum of squares is the number of odd coordinates, mod 4. On the sheet route: the parity of the first sheets. -/
theorem sq_sum_emod_four (y : Fin n → ℤ) :
    (∑ i, y i ^ 2) % 4 = ((univ.filter (fun i => Odd (y i))).card : ℤ) % 4 := by
  have h : ∀ i, y i ^ 2 % 4 = (if Odd (y i) then 1 else 0) % 4 := by
    intro i
    by_cases hi : Odd (y i)
    · rw [if_pos hi, sq_emod_four_of_odd hi]; rfl
    · rw [if_neg hi, sq_emod_four_of_even (Int.not_odd_iff_even.mp hi)]; rfl
  rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_int_mod,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Every vector of `sheet0 ∪ sheetA` of a doubly-even code has `Σ yᵢ² ≡ 0 mod 4`: Construction A is even. On the
sheet route: the second sheet A never changes the parity. -/
theorem sheetA_sq_sum {C : Set (Finset (Fin n))} (hC : DoublyEven C) {y : Fin n → ℤ}
    (hy : univ.filter (fun i => Odd (y i)) ∈ C) : (∑ i, y i ^ 2) % 4 = 0 := by
  rw [sq_sum_emod_four]
  have := hC _ hy
  omega

theorem sq_emod_sixteen_of_odd {v : ℤ} (h : Odd v) :
    (v ^ 2 - 1 - 2 * v + 2 * (if v % 4 = 3 then -1 else 1)) % 16 = 0 := by
  have h4 : v % 4 = 1 ∨ v % 4 = 3 := by
    obtain ⟨k, rfl⟩ := h; omega
  rcases h4 with h4 | h4
  · rw [if_neg (by omega)]
    obtain ⟨q, hq⟩ : ∃ q, v = 4 * q + 1 := ⟨v / 4, by omega⟩
    subst hq
    have : (4 * q + 1) ^ 2 - 1 - 2 * (4 * q + 1) + 2 * 1 = 16 * q ^ 2 := by ring
    rw [this]; omega
  · rw [if_pos h4]
    obtain ⟨q, hq⟩ : ∃ q, v = 4 * q + 3 := ⟨v / 4, by omega⟩
    subst hq
    have : (4 * q + 3) ^ 2 - 1 - 2 * (4 * q + 3) + 2 * -1 = 16 * (q ^ 2 + q) := by ring
    rw [this]; omega

/-- Every vector of `sheetB` of a doubly-even code of length `n ≡ 0 mod 8` has `Σ xᵢ² ≡ n + 8 (mod 16)`. On the
sheet route: the parity the swap brings in. -/
theorem sheetB_sq_sum {C : Set (Finset (Fin n))} (hC : DoublyEven C) (hn : n % 8 = 0) {x : Fin n → ℤ}
    (hx : x ∈ sheetB C) : (∑ i, x i ^ 2) % 16 = ((n : ℤ) + 8) % 16 := by
  obtain ⟨hodd, hc, hs⟩ := hx
  set k := (univ.filter (fun i => x i % 4 = 3)).card
  have hk := hC _ hc
  have hsplit : (∑ i, (if x i % 4 = 3 then (-1 : ℤ) else 1)) = (n : ℤ) - 2 * k := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard := Finset.card_filter_add_card_filter_not (s := univ) (fun i : Fin n => x i % 4 = 3)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have : ((univ.filter (fun i : Fin n => ¬ x i % 4 = 3)).card : ℤ) = n - k := by
      have h' : (k : ℤ) + (univ.filter (fun i : Fin n => ¬ x i % 4 = 3)).card = n := by exact_mod_cast hcard
      linarith
    rw [this]; ring
  have hterm : (∑ i, (x i ^ 2 - 1 - 2 * x i + 2 * (if x i % 4 = 3 then -1 else 1))) % 16 = 0 := by
    rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun i _ => sq_emod_sixteen_of_odd (hodd i))]
    simp
  have hexpand : (∑ i, (x i ^ 2 - 1 - 2 * x i + 2 * (if x i % 4 = 3 then (-1 : ℤ) else 1)))
      = (∑ i, x i ^ 2) - n - 2 * (∑ i, x i) + 2 * ((n : ℤ) - 2 * k) := by
    rw [← hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    simp
  rw [hexpand] at hterm
  have hk' : (k : ℤ) % 4 = 0 := by exact_mod_cast hk
  have hn' : (n : ℤ) % 8 = 0 := by exact_mod_cast hn
  omega

/-- The vector `(−3, 1, …, 1)`: it lies in `sheetB` of any code containing the empty word, for `n = 8m`, `m ≥ 1`. On the
sheet route: the witness that the odd sheet is not empty. -/
def sVec (m : ℕ) (hm : 1 ≤ m) : Fin (8 * m) → ℤ :=
  fun i => if i = ⟨0, by omega⟩ then -3 else 1

theorem sVec_mem {m : ℕ} (hm : 1 ≤ m) {C : Set (Finset (Fin (8 * m)))} (h0 : ∅ ∈ C) :
    sVec m hm ∈ sheetB C := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold sVec; split_ifs
    · exact ⟨-2, by norm_num⟩
    · exact odd_one
  · have : univ.filter (fun i => sVec m hm i % 4 = 3) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold sVec; split_ifs <;> norm_num
    rw [this]; exact h0
  · have hsum : (∑ i, sVec m hm i) = 8 * m - 4 := by
      unfold sVec
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : (univ.filter (fun i : Fin (8 * m) => i = ⟨0, by omega⟩)).card = 1 := by
        rw [Finset.filter_eq' univ]; simp
      have h2 : (univ.filter (fun i : Fin (8 * m) => ¬ i = ⟨0, by omega⟩)).card = 8 * m - 1 := by
        have := Finset.card_filter_add_card_filter_not (s := univ)
          (fun i : Fin (8 * m) => i = ⟨0, by omega⟩)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      rw [h1, h2]; push_cast [show 1 ≤ 8 * m by omega]; ring
    rw [hsum]; omega

/-- For a doubly-even code containing the empty word, of length `n = 8m` (`m ≥ 1`): every vector of the odd sheet has
`Σ xᵢ² ≡ 0 mod 16` (the sheet is even) exactly when `m` is odd. On the sheet route: the swap keeps the lattice even
only at `D = 8, 24, 40, …`. -/
theorem sheetB_even_iff {m : ℕ} (hm : 1 ≤ m) {C : Set (Finset (Fin (8 * m)))} (hC : DoublyEven C) (h0 : ∅ ∈ C) :
    (∀ x ∈ sheetB C, (∑ i, x i ^ 2) % 16 = 0) ↔ Odd m := by
  have hn : (8 * m) % 8 = 0 := by omega
  constructor
  · intro h
    have h1 := h _ (sVec_mem hm h0)
    rw [sheetB_sq_sum hC hn (sVec_mem hm h0)] at h1
    push_cast at h1
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ho
    · exfalso; push_cast at h1; omega
    · exact ho
  · intro ho x hx
    rw [sheetB_sq_sum hC hn hx]
    obtain ⟨k, rfl⟩ := ho
    push_cast; omega

/-- The rung sign: `eisMult m` is negative on the whole unitary line exactly when `m` is odd (from the frozen
`eis_multiplier_sign`). On the sheet route: the Lorentzian rungs. -/
theorem rung_negative_iff {m : ℕ} (hm : 1 ≤ m) : (∀ t : ℝ, RH.AttackCurves.eisMult m t < 0) ↔ Odd m := by
  constructor
  · intro h
    have hs := RH.AttackCurves.eis_multiplier_sign m hm 0
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, one_mul] at hs; exact absurd (h 0) (not_lt.mpr hs.le)
    · exact ho
  · intro ho t
    have hs := RH.AttackCurves.eis_multiplier_sign m hm t
    rw [ho.neg_one_pow] at hs
    linarith

/-- The odd sheet is even exactly at the rungs whose Eisenstein multiplier is negative on the whole line. On the sheet
route: the swap and the rung sign are one condition. -/
theorem sheetB_even_iff_rung_negative {m : ℕ} (hm : 1 ≤ m) {C : Set (Finset (Fin (8 * m)))} (hC : DoublyEven C)
    (h0 : ∅ ∈ C) :
    (∀ x ∈ sheetB C, (∑ i, x i ^ 2) % 16 = 0) ↔ ∀ t : ℝ, RH.AttackCurves.eisMult m t < 0 := by
  rw [sheetB_even_iff hm hC h0, rung_negative_iff hm]

/-! ## 3. Roots -/

theorem sq_ge_one_of_odd {v : ℤ} (h : Odd v) : 1 ≤ v ^ 2 := by
  have : v ≠ 0 := by rintro rfl; norm_num at h
  nlinarith [sq_nonneg v, Int.one_le_abs this, sq_abs v]

theorem two_mul_sub_sq_of_even {v : ℤ} (h : Even v) : (2 * v - v ^ 2) % 8 = 0 := by
  obtain ⟨z, rfl⟩ := h
  have : 2 * (z + z) - (z + z) ^ 2 = 4 * (z * (1 - z)) := by ring
  rw [this]
  have : (z * (1 - z)) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · rw [Int.mul_emod, hz]; simp
    · rw [Int.mul_emod, Int.sub_emod, hz]; simp
  omega

/-- The odd sheet has no vector of norm 2 (`Σ xᵢ² = 16`) when `n > 16`. On the sheet route: the swap brings in no roots. -/
theorem sheetB_rootless {C : Set (Finset (Fin n))} (hn : 16 < n) {x : Fin n → ℤ} (hx : x ∈ sheetB C) :
    (∑ i, x i ^ 2) ≠ 16 := by
  have : (n : ℤ) ≤ ∑ i, x i ^ 2 := by
    calc (n : ℤ) = ∑ _i : Fin n, (1 : ℤ) := by simp
      _ ≤ ∑ i, x i ^ 2 := Finset.sum_le_sum (fun i _ => sq_ge_one_of_odd (hx.1 i))
  intro h; rw [h] at this; omega

/-- The shared sheet has no vector of norm 2 (`Σ yᵢ² = 4`) when no word has weight 4. On the sheet route: Golay's
minimum weight 8 keeps the shared sheet free of roots. -/
theorem sheet0_rootless {C : Set (Finset (Fin n))} (hC : DoublyEven C) (h4 : ∀ c ∈ C, c.card ≠ 4)
    {y : Fin n → ℤ} (hy : y ∈ sheet0 C) : (∑ i, y i ^ 2) ≠ 4 := by
  intro h
  obtain ⟨hc, hs⟩ := hy
  set c := univ.filter (fun i => Odd (y i))
  have hcard : (c.card : ℤ) ≤ ∑ i, y i ^ 2 := by
    calc (c.card : ℤ) = ∑ i ∈ c, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ c, y i ^ 2 := Finset.sum_le_sum (fun i hi => sq_ge_one_of_odd (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, y i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sq_nonneg (y i))
  have hc0 : c.card = 0 := by
    have := hC c hc; have := h4 c hc
    have : (c.card : ℤ) ≤ 4 := h ▸ hcard
    omega
  have heven : ∀ i, Even (y i) := by
    intro i
    by_contra hne
    have : i ∈ c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Int.not_even_iff_odd.mp hne⟩
    rw [Finset.card_eq_zero.mp hc0] at this; simp at this
  have hmod : (∑ i, (2 * y i - y i ^ 2)) % 8 = 0 := by
    rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun i _ => two_mul_sub_sq_of_even (heven i))]; simp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h] at hmod
  omega

/-- The vectors `±2eᵢ` lie in Construction A's second sheet and have norm 2. On the sheet route: the roots the swap
removes. -/
theorem sheetA_root {C : Set (Finset (Fin n))} (h0 : ∅ ∈ C) (i : Fin n) :
    (fun j => if j = i then (2 : ℤ) else 0) ∈ sheetA C ∧ (∑ j, (if j = i then (2 : ℤ) else 0) ^ 2) = 4 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : univ.filter (fun j => Odd (if j = i then (2 : ℤ) else 0)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      split_ifs <;> decide
    rw [this]; exact h0
  · simp
  · simp [ite_pow]

/-! ## 4. The codes, checked by the kernel -/

/-- The span of a list of masks: every XOR of a sublist. -/
def span2 (gens : List ℕ) : List ℕ :=
  gens.foldl (fun acc g => acc ++ acc.map (fun w => w ^^^ g)) [0]

/-- The support of a mask. -/
def supp (n w : ℕ) : Finset (Fin n) := univ.filter (fun i : Fin n => w.testBit i)

/-- The code of a list of masks, as supports. -/
def codeOf (n : ℕ) (words : List ℕ) : Set (Finset (Fin n)) := {c | ∃ w ∈ words, c = supp n w}

/-- A basis of the extended binary quadratic-residue code mod 23 (bit `x` for `x ∈ 𝔽₂₃`, bit 23 for `∞`). -/
def golayGens : List ℕ :=
  [7973, 15946, 17118, 42195, 84390, 145311, 290622, 1005026, 1179174, 2358348, 4716696, 8729438]

/-- A basis of the extended binary quadratic-residue code mod 7 (bit `x` for `x ∈ 𝔽₇`, bit 7 for `∞`). -/
def qr7Gens : List ℕ := [29, 58, 78, 150]

def golayWords : List ℕ := span2 golayGens
def qr7Words : List ℕ := span2 qr7Gens

/-- The weight of a mask on `n` bits, as a list count (what the kernel evaluates). -/
def wt (n w : ℕ) : ℕ := ((List.range n).filter (fun i => w.testBit i)).length

theorem card_supp (n w : ℕ) : (supp n w).card = wt n w := by
  unfold supp wt
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if w.testBit i = true then 1 else 0) n]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

/-- The weight enumerator of the extended quadratic-residue code mod 23 is Golay's: `1, 759, 2576, 759, 1` at weights
`0, 8, 12, 16, 24` over 4096 listed words. On the sheet route: the Golay code. -/
theorem golay_enumerator :
    (golayWords.map (wt 24)).count 0 = 1 ∧ (golayWords.map (wt 24)).count 8 = 759 ∧
    (golayWords.map (wt 24)).count 12 = 2576 ∧ (golayWords.map (wt 24)).count 16 = 759 ∧
    (golayWords.map (wt 24)).count 24 = 1 ∧ golayWords.length = 4096 := by
  decide +kernel

theorem golay_bad_count : golayWords.countP (fun w => !(wt 24 w % 4 == 0 && wt 24 w != 4)) = 0 := by
  decide +kernel

/-- Every word of the extended quadratic-residue code mod 23 has weight divisible by 4 and different from 4. On the
sheet route: the two properties of Golay the swap uses. -/
theorem golay_weights : ∀ w ∈ golayWords, (supp 24 w).card % 4 = 0 ∧ (supp 24 w).card ≠ 4 := by
  intro w hw
  rw [card_supp]
  simpa using List.countP_eq_zero.mp golay_bad_count w hw

/-- The map `x ↦ −1/x` of `P¹(𝔽₂₃)` on the coordinates `0, …, 22, ∞ = 23` (`0 ↔ ∞`). -/
def swap23 (x : ℕ) : ℕ :=
  if x = 23 then 0 else if x = 0 then 23
  else (23 - ((List.range 23).find? (fun y => (x * y) % 23 = 1)).getD 0) % 23

/-- The image of a mask under a map of the coordinates. -/
def permMask (f : ℕ → ℕ) (n w : ℕ) : ℕ :=
  ((List.range n).filter (fun i => w.testBit i)).foldl (fun acc i => acc ||| (1 <<< f i)) 0

/-- The swap `x ↦ −1/x` of `P¹(𝔽₂₃)` (`0 ↔ ∞`) maps each of the 12 basis words of the Golay code into the code (a
coordinate map commutes with XOR, so the code is mapped into itself). On the sheet route: the Fricke-type involution on
the code's coordinates. -/
theorem golay_swap_invariant : ∀ g ∈ golayGens, permMask swap23 24 g ∈ golayWords := by
  decide +kernel

/-- The weights of the extended quadratic-residue code mod 7: `1, 14, 1` at `0, 4, 8`. On the sheet route: the
extended Hamming code. -/
theorem qr7_enumerator :
    (qr7Words.map (wt 8)).count 0 = 1 ∧ (qr7Words.map (wt 8)).count 4 = 14 ∧
    (qr7Words.map (wt 8)).count 8 = 1 ∧ qr7Words.length = 16 := by
  decide +kernel

theorem qr7_weights : ∀ w ∈ qr7Words, (supp 8 w).card % 4 = 0 := by
  intro w hw
  rw [card_supp]
  revert w; decide +kernel

/-- The relabelling of the 8 coordinates of `P¹(𝔽₇)` onto the cube `Fin 3 → Fin 2` (little-endian index). -/
def perm7 : ℕ → ℕ := fun i => [0, 1, 2, 4, 6, 3, 7, 5].getD i 0

/-- The cube word of the character `a`: the points `x` with `a·x` odd, as a mask over the little-endian index. -/
def cubeWord (a : RH.CodeHodge.Cube 3) : ℕ :=
  ((List.finRange 8).filter (fun j => (∑ p, (a p).val * ((finFunctionFinEquiv.symm j : RH.CodeHodge.Cube 3) p).val)
    % 2 = 1)).foldl (fun acc j => acc ||| (1 <<< j.val)) 0

/-- Relabelled, the extended quadratic-residue code mod 7 is the code of the sealed cube characters: its words are the
cube words `{x : a·x odd}` and their complements. On the sheet route: the `CodeHodge` cube code is the `p = 7` member
of the family whose `p = 23` member is Golay. -/
theorem qr7_eq_cube :
    (∀ w ∈ qr7Words, ∃ a : RH.CodeHodge.Cube 3, permMask perm7 8 w = cubeWord a ∨
      permMask perm7 8 w = 255 ^^^ cubeWord a) ∧
    ∀ a : RH.CodeHodge.Cube 3, cubeWord a ∈ qr7Words.map (permMask perm7 8) ∧
      (255 ^^^ cubeWord a) ∈ qr7Words.map (permMask perm7 8) := by
  decide +kernel

/-- The cube word is the support of the `−1` entries of the sealed character matrix `codeMat 3`. On the sheet route:
the bridge from the masks to `CodeHodge.codeMat`. -/
theorem codeMat_eq_neg_one_iff (a x : RH.CodeHodge.Cube 3) :
    RH.CodeHodge.codeMat 3 a x = -1 ↔ (∑ p, (a p).val * (x p).val) % 2 = 1 := by
  unfold RH.CodeHodge.codeMat
  rcases Nat.even_or_odd (∑ p, (a p).val * (x p).val) with h | h
  · rw [h.neg_one_pow]; constructor
    · intro h1; norm_num at h1
    · intro h1; exact absurd h1 (by rw [Nat.even_iff.mp h]; norm_num)
  · rw [h.neg_one_pow]; exact ⟨fun _ => Nat.odd_iff.mp h, fun _ => rfl⟩

/-! ## 5. The swap at 23 and at 7 -/

theorem golay_doublyEven : DoublyEven (codeOf 24 golayWords) := by
  rintro c ⟨w, hw, rfl⟩; exact (golay_weights w hw).1

theorem golay_no_four : ∀ c ∈ codeOf 24 golayWords, c.card ≠ 4 := by
  rintro c ⟨w, hw, rfl⟩; exact (golay_weights w hw).2

theorem golay_empty : (∅ : Finset (Fin 24)) ∈ codeOf 24 golayWords :=
  ⟨0, by decide +kernel, by ext i; simp [supp]⟩

/-- At `p = 23` (`D = 24 = 8·3`): with the Golay code, the shared sheet and the odd sheet are even and have no vector
of norm 2, the odd sheet's evenness is the negative rung multiplier at `m = 3`, and Construction A's second sheet has
the roots `2eᵢ`. On the sheet route: the swap is the whole difference between Construction A and the Leech sheet. -/
theorem golay_swap :
    (∀ y ∈ sheet0 (codeOf 24 golayWords), (∑ i, y i ^ 2) % 4 = 0 ∧ (∑ i, y i ^ 2) ≠ 4) ∧
    (∀ x ∈ sheetB (codeOf (8 * 3) golayWords), (∑ i, x i ^ 2) % 16 = 0 ∧ (∑ i, x i ^ 2) ≠ 16) ∧
    (∀ t : ℝ, RH.AttackCurves.eisMult 3 t < 0) ∧
    (∀ i : Fin 24, (fun j => if j = i then (2 : ℤ) else 0) ∈ sheetA (codeOf 24 golayWords)) := by
  refine ⟨fun y hy => ⟨sheetA_sq_sum golay_doublyEven hy.1, sheet0_rootless golay_doublyEven golay_no_four hy⟩,
    fun x hx => ⟨(sheetB_even_iff (by norm_num) golay_doublyEven golay_empty).mpr ⟨1, rfl⟩ x hx,
      sheetB_rootless (by norm_num) hx⟩,
    (rung_negative_iff (by norm_num)).mpr ⟨1, rfl⟩, fun i => (sheetA_root golay_empty i).1⟩

theorem qr7_doublyEven : DoublyEven (codeOf 8 qr7Words) := by
  rintro c ⟨w, hw, rfl⟩; exact qr7_weights w hw

theorem qr7_empty : (∅ : Finset (Fin 8)) ∈ codeOf 8 qr7Words :=
  ⟨0, by decide +kernel, by ext i; simp [supp]⟩

/-- At `p = 7` (`D = 8`): with the Hamming code, the odd sheet is even (the rung multiplier at `m = 1` is negative) but
has the root `(−3, 1, …, 1)`, and the shared sheet has a root on a weight-4 word: the swap changes nothing about roots.
On the sheet route: `E₈ = D₈ ∪ (D₈ + spinor)` either way. -/
theorem hamming_swap :
    (∀ x ∈ sheetB (codeOf (8 * 1) qr7Words), (∑ i, x i ^ 2) % 16 = 0) ∧
    sVec 1 le_rfl ∈ sheetB (codeOf (8 * 1) qr7Words) ∧ (∑ i, sVec 1 le_rfl i ^ 2) = 16 := by
  refine ⟨(sheetB_even_iff le_rfl qr7_doublyEven qr7_empty).mpr odd_one, sVec_mem le_rfl qr7_empty, ?_⟩
  decide +kernel

/-! ## 6. The Golay sheet pair feeds the Leech lock -/

theorem sheetB_card_le {C : Set (Finset (Fin n))} {x : Fin n → ℤ} (hx : x ∈ sheetB C) :
    (n : ℤ) ≤ ∑ i, x i ^ 2 :=
  calc (n : ℤ) = ∑ _i : Fin n, (1 : ℤ) := by simp
    _ ≤ ∑ i, x i ^ 2 := Finset.sum_le_sum (fun i _ => sq_ge_one_of_odd (hx.1 i))

/-- The shells of the Golay sheet pair `sheet0 ∪ sheetB`: the number of its vectors of norm `2n` (`Σ yᵢ² = 4n` on
`sheet0`, `Σ xᵢ² = 16n` on `sheetB`), i.e. the `q`-coefficients of its theta series. On the sheet route: the lattice
side of the Leech lock. -/
noncomputable def golayShell (n : ℕ) : ℕ :=
  {y | y ∈ sheet0 (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 4 * (n : ℤ)}.ncard +
    {x | x ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, x i ^ 2 = 16 * (n : ℤ)}.ncard

/-- The sheet pair has one vector of norm 0. On the sheet route: the constant term `1` of its theta series. -/
theorem golayShell_zero : golayShell 0 = 1 := by
  have h0 : {y : Fin 24 → ℤ | y ∈ sheet0 (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 4 * ((0 : ℕ) : ℤ)} = {0} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Nat.cast_zero, mul_zero]
    constructor
    · rintro ⟨-, hs⟩
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).mp hs i (Finset.mem_univ _)
      simpa using this
    · rintro rfl
      refine ⟨⟨?_, by simp⟩, by simp⟩
      have : univ.filter (fun i : Fin 24 => Odd ((0 : Fin 24 → ℤ) i)) = ∅ := by
        ext i; simp
      rw [this]; exact golay_empty
  have h1 : {x : Fin 24 → ℤ | x ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, x i ^ 2 = 16 * ((0 : ℕ) : ℤ)} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, Nat.cast_zero, mul_zero]
    intro hx hs
    have := sheetB_card_le hx
    rw [hs] at this; norm_num at this
  unfold golayShell
  rw [h0, h1, Set.ncard_singleton, Set.ncard_empty]

/-- The sheet pair has no vector of norm 2. On the sheet route: the vanishing `q¹` coefficient that pins the form. -/
theorem golayShell_one : golayShell 1 = 0 := by
  have h0 : {y : Fin 24 → ℤ | y ∈ sheet0 (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 4 * ((1 : ℕ) : ℤ)} = ∅ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, Nat.cast_one, mul_one]
    exact fun hy => sheet0_rootless golay_doublyEven golay_no_four hy
  have h1 : {x : Fin 24 → ℤ | x ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, x i ^ 2 = 16 * ((1 : ℕ) : ℤ)} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, Nat.cast_one, mul_one]
    exact fun hx => sheetB_rootless (by norm_num) hx
  unfold golayShell
  rw [h0, h1, Set.ncard_empty]

open UpperHalfPlane ModularForm in
open scoped MatrixGroups ArithmeticFunction.sigma in
/-- The cited input: the theta series of the Golay sheet pair is a level-one modular form of weight 12, i.e. a form
whose `q`-coefficients are `golayShell n`. For an even unimodular lattice in `ℝ²⁴` this is the thesis's
`thetaSeries_is_modularForm_weight12` (Poisson summation; not imported here). On the sheet route: the open input of the
Golay lock door. -/
def GolayThetaModular : Prop :=
  ∃ Θ : ModularForm 𝒮ℒ 12, ∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)

open UpperHalfPlane ModularForm in
open scoped MatrixGroups ArithmeticFunction.sigma in
/-- A level-one weight-12 form whose `q`-coefficients are the Golay sheet pair's shells is the lock form
`Θ_Λ = E₁₂ − (65520/691)Δ`, its `L`-series is `Z_Λ`, and every shell is `(65520/691)(σ₁₁(n) − τ(n))`. On the sheet
route: the sheet pair's rootlessness pins its theta series to the lock form. -/
theorem golay_theta_eq_leech (Θ : ModularForm 𝒮ℒ 12) (hΘ : ∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) :
    Θ = RH.LeechLock.ThetaLeech ∧
      ModularForm.L (Γ := 𝒮ℒ) (k := 12) (by norm_num) Θ = RH.LeechLock.ZLeech ∧
      ∀ n, n ≠ 0 → (golayShell n : ℂ) = 65520 / 691 * ((σ 11 n : ℂ) - RH.LeechLock.tau n) := by
  have h0 : (golayShell 0 : ℂ) = 1 := by rw [golayShell_zero]; simp
  have h1 : (golayShell 1 : ℂ) = 0 := by rw [golayShell_one]; simp
  obtain ⟨hr, hL⟩ := RH.LeechLock.leech_shells (fun n => (golayShell n : ℂ)) Θ hΘ h0 h1
  exact ⟨RH.LeechLock.leech_theta_unique Θ (by rw [hΘ, h0]) (by rw [hΘ, h1]), hL, hr⟩

open UpperHalfPlane ModularForm in
open scoped MatrixGroups ArithmeticFunction.sigma in
/-- Given the cited input, the sheet pair has 196560 vectors of norm 4 (the count `scratch/two_sheets.py` measures
directly). On the sheet route: the check that the cited form is this lattice's. -/
theorem golayShell_two (Θ : ModularForm 𝒮ℒ 12) (hΘ : ∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) :
    golayShell 2 = 196560 := by
  have h := (golay_theta_eq_leech Θ hΘ).2.2 2 (by norm_num)
  rw [RH.LeechLock.tau_two] at h
  have hσ : (σ 11 2 : ℂ) = 2049 := by
    rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors Nat.prime_two]; norm_num
  rw [hσ] at h
  have : (golayShell 2 : ℂ) = 196560 := by rw [h]; norm_num
  exact_mod_cast this

open UpperHalfPlane ModularForm in
open scoped MatrixGroups in
/-- The Golay lock: the zeros of `L(Θ, s) + (65520/691) L(Δ, s)` in the strip lie on `Re s = ½`, with `Θ` the theta
series of the Golay sheet pair. On the sheet route: RH read on the sheet pair's Epstein zeta. -/
def GolayLockSumOnLine (Θ : ModularForm 𝒮ℒ 12) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    ModularForm.L (Γ := 𝒮ℒ) (k := 12) (by norm_num) Θ s + 65520 / 691 * RH.LeechLock.LDelta s = 0 → s.re = 1 / 2

open UpperHalfPlane ModularForm in
open scoped MatrixGroups in
/-- **The door.** For a level-one weight-12 form whose `q`-coefficients are the Golay sheet pair's shells,
`RiemannHypothesis ↔ GolayLockSumOnLine Θ`, through the sealed `RH.LeechLock.riemannHypothesis_iff_leechLockSum`. On
the sheet route: the Golay code's lattice is the lattice side of the Leech lock. -/
theorem riemannHypothesis_iff_golayLock (Θ : ModularForm 𝒮ℒ 12)
    (hΘ : ∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) :
    RiemannHypothesis ↔ GolayLockSumOnLine Θ := by
  rw [RH.LeechLock.riemannHypothesis_iff_leechLockSum]
  unfold RH.LeechLock.LeechLockSumOnLine GolayLockSumOnLine
  rw [(golay_theta_eq_leech Θ hΘ).2.1]

open UpperHalfPlane ModularForm in
open scoped MatrixGroups in
/-- **The door, from the cited input.** If the Golay sheet pair's theta series is a level-one weight-12 modular form,
RH is equivalent to its lock. On the sheet route: the Golay lock with its one cited input. -/
theorem riemannHypothesis_iff_golayLock_of_modular (h : GolayThetaModular) :
    ∃ Θ : ModularForm 𝒮ℒ 12, (∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) ∧
      (RiemannHypothesis ↔ GolayLockSumOnLine Θ) := by
  obtain ⟨Θ, hΘ⟩ := h
  exact ⟨Θ, hΘ, riemannHypothesis_iff_golayLock Θ hΘ⟩

end RH.TwoSheets

#print axioms RH.TwoSheets.sheetB_sq_sum
#print axioms RH.TwoSheets.sheetB_even_iff_rung_negative
#print axioms RH.TwoSheets.sheet0_rootless
#print axioms RH.TwoSheets.golay_weights
#print axioms RH.TwoSheets.golay_enumerator
#print axioms RH.TwoSheets.golay_swap_invariant
#print axioms RH.TwoSheets.qr7_eq_cube
#print axioms RH.TwoSheets.codeMat_eq_neg_one_iff
#print axioms RH.TwoSheets.golay_swap
#print axioms RH.TwoSheets.hamming_swap
#print axioms RH.TwoSheets.golayShell_zero
#print axioms RH.TwoSheets.golayShell_one
#print axioms RH.TwoSheets.golay_theta_eq_leech
#print axioms RH.TwoSheets.golayShell_two
#print axioms RH.TwoSheets.riemannHypothesis_iff_golayLock
#print axioms RH.TwoSheets.riemannHypothesis_iff_golayLock_of_modular
