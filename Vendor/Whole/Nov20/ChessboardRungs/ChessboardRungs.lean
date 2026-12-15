-- MOVED from intake/raw/plans_2026-11-20/chessboard_rungs/ChessboardRungs.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# ChessboardRungs: the chessboard's division of the exponent, coins as walls, and the doubling rungs of a zero pair

Tom, 2026-11-20: "wha tbouat phi^(n) dimesion or a prime/24 or dimension", "look what we did in the yggap repo",
"3,6, 12, 24, 48", "rungs". In the sibling repository `new-physics/ym_gap` the chessboard estimate
(`YMGap/CubeChessboard.lean`) bounds a word by the configuration of its 48 copies, `z^48 ≤ c`, so a rung `φ⁻ⁿ` on the
cube-invariant sector is `φ^{−n/48}` on every word (`YMGap/GoldenCubeGap.lean`), and doubling the time period doubles
the rung of a pair, `t ↦ t² − 2` (`YMGap/BraidTime.lean`). This file states the same three things on our side.

* §1 The abstract chessboard estimate (`chessboard`), as in `YMGap/CubeChessboard.lean`: walls, folds, and
  `z(B)^N ≤ c^{count B}` from the Schwarz inequality across each wall.
* §2 Coins as walls: the chambers are the sign patterns of `k` coins, a wall flips one coin, and the folds reach the
  all-heads chamber (`reach_coins`), so `z^(2^k) ≤ c` for one chamber (`chessboard_coins_one`); in exponents,
  `exponent_div_copies`, `exponent_div_coins`: a bound `x^E` on the configuration of all copies is `x^{E/2^k}` on one.
  One coin halves the exponent.
* §3 The zero pair on the ladder: `pairLadder β x = x^{2β−1} + x^{1−2β}` is at least 2, equals 2 exactly on the line
  (`pairLadder_eq_two_iff`), and squaring the scale is `t ↦ t² − 2` (`pairLadder_sq`); a pair on rung `m`
  (`OnRung`: its ratio is `φ^{2m}`) is on rung `2m` at the squared scale (`onRung_double`), so from rung 3 the rungs
  are 6, 12, 24, 48 at `x², x⁴, x⁸, x¹⁶` (`rungs`).
* §4 The square root as a division by the copies: an excess `E ≤ x^{1+ε}` carried once by an object of multiplicity
  `m ≥ x^{1/2−ε}` is `E/m ≤ x^{1/2+2ε}` per copy (`per_copy_sqrt`).

On the proof path these are the forms of the multiplicity step (`RH.GzAuxiliary.exists_aux_rounding_once`,
`RH.AlpoSkeleton.Gm_le_of_levelAuxM`: an excess divided by the multiplicity) and of the pair's boost
(`RH.GoldenRungs.boost`). Nothing here supplies a Schwarz inequality across a wall or a bound on the configuration of
all copies: those are the hypotheses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ChessboardRungs

open Real
open scoped goldenRatio

/-! ## 1. The abstract chessboard: folds and a maximum -/

section abstract

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A wall of a set of chambers: the side of each chamber, and the reflection, which swaps the sides. On the proof
path a wall is one reflection (one coin flip) across which a Schwarz inequality is asked. -/
structure Wall (W : Type*) where
  side : W → Bool
  refl : W → W
  refl_refl : ∀ w, refl (refl w) = w
  refl_side : ∀ w, side (refl w) = !side w

namespace Wall

variable (h : Wall W)

/-- Fold onto the positive side. -/
def foldP (w : W) : W := if h.side w then w else h.refl w

/-- Fold onto the negative side. -/
def foldM (w : W) : W := if h.side w then h.refl w else w

/-- The reflection as a permutation. -/
def reflEquiv : W ≃ W := Function.Involutive.toPerm h.refl h.refl_refl

end Wall

/-- The number of chambers marked by `B`. -/
def count (B : W → Bool) : ℕ := ∑ w, if B w then 1 else 0

/-- The two folds of a marking mark `2 · count B` chambers together. On the proof path it is why the exponent is
shared equally among the copies. -/
lemma count_fold (h : Wall W) (B : W → Bool) :
    count (B ∘ h.foldP) + count (B ∘ h.foldM) = 2 * count B := by
  unfold count
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ w, ((if (B ∘ h.foldP) w then 1 else 0) + (if (B ∘ h.foldM) w then 1 else 0) : ℕ)
      = (if B w then 1 else 0) + (if B (h.refl w) then 1 else 0) := by
    intro w
    simp only [Function.comp_apply, Wall.foldP, Wall.foldM]
    by_cases hs : h.side w = true
    · simp [hs]
    · simp [hs]; ring
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib]
  have hr : ∑ w, (if B (h.refl w) then 1 else 0 : ℕ) = ∑ w, (if B w then 1 else 0 : ℕ) :=
    Equiv.sum_comp h.reflEquiv (fun w => (if B w then 1 else 0 : ℕ))
  rw [hr]
  ring

/-- The composite of the positive folds along a list of walls. -/
def comp : List (Wall W) → W → W
  | [] => id
  | h :: l => h.foldP ∘ comp l

/-- The chessboard estimate: if a nonnegative function `z` of the markings has the Schwarz inequality
`z(B)² ≤ z(B ∘ fold₊) z(B ∘ fold₋)` across each wall of a list whose positive folds carry every chamber to one, the
empty marking has `z ≤ 1` and the full marking `z ≤ c`, then `z(B)^N ≤ c^{count B}`, `N` the number of chambers. On the
proof path it turns a bound on the configuration of all copies into a bound on one copy with the exponent divided by
the number of copies. -/
theorem chessboard (walls : List (Wall W)) (z : (W → Bool) → ℝ) (hz : ∀ B, 0 ≤ z B) {c : ℝ} (hc : 0 < c)
    (hS : ∀ h ∈ walls, ∀ B, z B ^ 2 ≤ z (B ∘ h.foldP) * z (B ∘ h.foldM))
    (e : W) (hreach : ∀ w, comp walls w = e)
    (h0 : z (fun _ => false) ≤ 1) (h1 : z (fun _ => true) ≤ c) (B : W → Bool) :
    z B ^ Fintype.card W ≤ c ^ count B := by
  set N := Fintype.card W
  let r : (W → Bool) → ℝ := fun B => z B ^ N / c ^ count B
  have hr0 : ∀ B, 0 ≤ r B := fun B => div_nonneg (pow_nonneg (hz B) N) (pow_nonneg hc.le _)
  have hrS : ∀ h ∈ walls, ∀ B, r B ^ 2 ≤ r (B ∘ h.foldP) * r (B ∘ h.foldM) := by
    intro h hh B
    have h2 := hS h hh B
    have hp : (z B ^ 2) ^ N ≤ (z (B ∘ h.foldP) * z (B ∘ h.foldM)) ^ N :=
      pow_le_pow_left₀ (sq_nonneg _) h2 N
    have hc2 : (c ^ count B) ^ 2 = c ^ count (B ∘ h.foldP) * c ^ count (B ∘ h.foldM) := by
      rw [← pow_add, count_fold, ← pow_mul, mul_comm]
    show (z B ^ N / c ^ count B) ^ 2 ≤ z (B ∘ h.foldP) ^ N / c ^ count (B ∘ h.foldP)
      * (z (B ∘ h.foldM) ^ N / c ^ count (B ∘ h.foldM))
    rw [div_pow, hc2, div_mul_div_comm, ← mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
    exact div_le_div_of_nonneg_right hp (mul_nonneg (pow_nonneg hc.le _) (pow_nonneg hc.le _))
  obtain ⟨Bm, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (W → Bool)) r Finset.univ_nonempty
  set M := r Bm with hM
  by_cases hM1 : M ≤ 1
  · have hB := (hmax B (Finset.mem_univ _)).trans hM1
    have hcB : 0 < c ^ count B := pow_pos hc _
    exact (div_le_one hcB).mp hB
  exfalso
  have hMpos : 0 < M := by linarith
  have hfold : ∀ h ∈ walls, ∀ B, r B = M → r (B ∘ h.foldP) = M := by
    intro h hh B hB
    have hP := hmax (B ∘ h.foldP) (Finset.mem_univ _)
    have hMm := hmax (B ∘ h.foldM) (Finset.mem_univ _)
    have hs := hrS h hh B
    rw [hB] at hs
    by_contra hne
    have hlt : r (B ∘ h.foldP) < M := lt_of_le_of_ne hP hne
    have := hr0 (B ∘ h.foldM)
    have := hr0 (B ∘ h.foldP)
    nlinarith
  have hcomp : ∀ l : List (Wall W), (∀ h ∈ l, h ∈ walls) → ∀ B, r B = M → r (B ∘ comp l) = M := by
    intro l
    induction l with
    | nil => intro _ B hB; exact hB
    | cons h l ih =>
      intro hl B hB
      have h1' := hfold h (hl h (List.mem_cons_self ..)) B hB
      have := ih (fun h' hh' => hl h' (List.mem_cons_of_mem _ hh')) (B ∘ h.foldP) h1'
      exact this
  have hconst := hcomp walls (fun _ hh => hh) Bm rfl
  have hfun : Bm ∘ comp walls = fun _ => Bm e := funext fun w => by
    simp only [Function.comp_apply, hreach]
  rw [hfun] at hconst
  have hle : r (fun _ => Bm e) ≤ 1 := by
    cases hbe : Bm e
    · show z (fun _ => false) ^ N / c ^ count (fun _ : W => false) ≤ 1
      have hc0 : count (fun _ : W => false) = 0 := by simp [count]
      rw [hc0, pow_zero, div_one]
      exact pow_le_one₀ (hz _) h0
    · show z (fun _ => true) ^ N / c ^ count (fun _ : W => true) ≤ 1
      have hcN : count (fun _ : W => true) = N := by simp [count, N]
      rw [hcN, div_le_one (pow_pos hc _)]
      exact pow_le_pow_left₀ (hz _) h1 N
  linarith

/-- The marking of one chamber marks one chamber. -/
lemma count_single (w₀ : W) : count (fun w => decide (w = w₀)) = 1 := by
  simp [count]

end abstract

/-! ## 2. Coins as walls -/

section coins

variable {k : ℕ}

/-- The wall of the coin `i`: a chamber is a sign pattern of the `k` coins, its side is the value of coin `i`, and the
reflection flips that coin. On the proof path a coin is a real character and its flip the twist by it. -/
def coinWall (i : Fin k) : Wall (Fin k → Bool) where
  side := fun w => w i
  refl := fun w => Function.update w i (!w i)
  refl_refl := fun w => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refl_side := fun w => by simp

/-- Folding across the wall of coin `i` sets that coin to heads. -/
lemma foldP_coinWall (i : Fin k) (w : Fin k → Bool) :
    (coinWall i).foldP w = Function.update w i true := by
  funext j
  unfold Wall.foldP coinWall
  by_cases h : w i = true
  · simp only [h, if_true]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  · have h' : w i = false := by simpa using h
    simp only [h', Bool.false_eq_true, if_false, Bool.not_false]

/-- Folding along a list of coins sets exactly those coins to heads. -/
lemma comp_coinWalls (l : List (Fin k)) (w : Fin k → Bool) (j : Fin k) :
    comp (l.map coinWall) w j = (w j || decide (j ∈ l)) := by
  induction l with
  | nil => simp [comp]
  | cons i l ih =>
    rw [List.map_cons]
    show (coinWall i).foldP (comp (l.map coinWall) w) j = _
    rw [foldP_coinWall]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, ih]

/-- The folds along all `k` coins carry every chamber to the all-heads chamber. -/
theorem reach_coins (w : Fin k → Bool) :
    comp ((List.finRange k).map coinWall) w = fun _ => true := by
  funext j
  rw [comp_coinWalls]
  simp

/-- The chessboard over `k` coins: with the Schwarz inequality across each coin's wall, `z(B)^(2^k) ≤ c^{count B}`.
On the proof path `k` coin flips are `2^k` copies. -/
theorem chessboard_coins (z : ((Fin k → Bool) → Bool) → ℝ) (hz : ∀ B, 0 ≤ z B) {c : ℝ} (hc : 0 < c)
    (hS : ∀ i : Fin k, ∀ B, z B ^ 2 ≤ z (B ∘ (coinWall i).foldP) * z (B ∘ (coinWall i).foldM))
    (h0 : z (fun _ => false) ≤ 1) (h1 : z (fun _ => true) ≤ c) (B : (Fin k → Bool) → Bool) :
    z B ^ 2 ^ k ≤ c ^ count B := by
  have h := chessboard ((List.finRange k).map coinWall) z hz hc
    (by
      intro h hh B
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hh
      exact hS i B)
    (fun _ => true) (fun w => reach_coins w) h0 h1 B
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  rwa [hcard] at h

/-- One chamber against all: `z(one chamber)^(2^k) ≤ c`. -/
theorem chessboard_coins_one (z : ((Fin k → Bool) → Bool) → ℝ) (hz : ∀ B, 0 ≤ z B) {c : ℝ} (hc : 0 < c)
    (hS : ∀ i : Fin k, ∀ B, z B ^ 2 ≤ z (B ∘ (coinWall i).foldP) * z (B ∘ (coinWall i).foldM))
    (h0 : z (fun _ => false) ≤ 1) (h1 : z (fun _ => true) ≤ c) (w₀ : Fin k → Bool) :
    z (fun w => decide (w = w₀)) ^ 2 ^ k ≤ c := by
  have h := chessboard_coins z hz hc hS h0 h1 (fun w => decide (w = w₀))
  rwa [count_single, pow_one] at h

end coins

/-- The division of the exponent by the copies: `z^N ≤ c ≤ x^E` gives `z ≤ x^{E/N}`. On the proof path it is the
chessboard read in exponents: a rate on the configuration of all `N` copies is that rate over `N` on each. -/
theorem exponent_div_copies {z c x E : ℝ} {N : ℕ} (hN : 0 < N) (hz : 0 ≤ z) (hx : 0 < x)
    (h : z ^ N ≤ c) (hc : c ≤ x ^ E) : z ≤ x ^ (E / N) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpow : (x ^ (E / N)) ^ N = x ^ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hN']
  have h2 : z ^ N ≤ (x ^ (E / N)) ^ N := by rw [hpow]; exact h.trans hc
  exact (pow_le_pow_iff_left₀ hz (Real.rpow_nonneg hx.le _) hN.ne').mp h2

/-- `k` coins divide the exponent by `2^k`: with the Schwarz inequality across each coin's wall and the configuration
of all chambers at most `x^E`, one chamber is at most `x^{E/2^k}`. One coin halves the exponent. -/
theorem exponent_div_coins {k : ℕ} (z : ((Fin k → Bool) → Bool) → ℝ) (hz : ∀ B, 0 ≤ z B) {x E : ℝ} (hx : 0 < x)
    (hS : ∀ i : Fin k, ∀ B, z B ^ 2 ≤ z (B ∘ (coinWall i).foldP) * z (B ∘ (coinWall i).foldM))
    (h0 : z (fun _ => false) ≤ 1) (h1 : z (fun _ => true) ≤ x ^ E) (w₀ : Fin k → Bool) :
    z (fun w => decide (w = w₀)) ≤ x ^ (E / (2 ^ k : ℕ)) :=
  exponent_div_copies (pow_pos (by norm_num) k) (hz _) hx
    (chessboard_coins_one z hz (Real.rpow_pos_of_pos hx E) hS h0 h1 w₀) le_rfl

/-! ## 3. The zero pair on the ladder -/

/-- The ladder value of the pair `x^β`, `x^{1−β}`: their ratio plus its inverse. On the proof path it is the boost of a
zero pair at the scale `x`, read as in `RH.GoldenRungs.boost`. -/
def pairLadder (β x : ℝ) : ℝ := x ^ (2 * β - 1) + x ^ (1 - 2 * β)

lemma pair_mul (β : ℝ) {x : ℝ} (hx : 0 < x) : x ^ (2 * β - 1) * x ^ (1 - 2 * β) = 1 := by
  rw [← Real.rpow_add hx, show 2 * β - 1 + (1 - 2 * β) = 0 by ring, Real.rpow_zero]

lemma sq_rpow (a : ℝ) {x : ℝ} (hx : 0 < x) : (x ^ 2) ^ a = x ^ a * x ^ a := by
  rw [sq, Real.mul_rpow hx.le hx.le]

/-- Squaring the scale is the ladder's doubling map `t ↦ t² − 2`. -/
theorem pairLadder_sq (β : ℝ) {x : ℝ} (hx : 0 < x) : pairLadder β (x ^ 2) = pairLadder β x ^ 2 - 2 := by
  unfold pairLadder
  rw [sq_rpow _ hx, sq_rpow _ hx]
  linear_combination (-2 : ℝ) * pair_mul β hx

/-- The ladder value of a pair is at least 2. -/
theorem two_le_pairLadder (β : ℝ) {x : ℝ} (hx : 0 < x) : 2 ≤ pairLadder β x := by
  unfold pairLadder
  have hA : 0 < x ^ (2 * β - 1) := Real.rpow_pos_of_pos hx _
  have hm := pair_mul β hx
  have h1 : x ^ (2 * β - 1) * (x ^ (2 * β - 1) + x ^ (1 - 2 * β) - 2) = (x ^ (2 * β - 1) - 1) ^ 2 := by
    linear_combination hm
  have h2 : 0 ≤ x ^ (2 * β - 1) * (x ^ (2 * β - 1) + x ^ (1 - 2 * β) - 2) := by rw [h1]; positivity
  have h3 := (mul_nonneg_iff_of_pos_left hA).mp h2
  linarith

/-- The pair is at the bottom of the ladder exactly on the line: for `x > 1`, the ladder value is 2 iff `β = ½`. -/
theorem pairLadder_eq_two_iff (β : ℝ) {x : ℝ} (hx : 1 < x) : pairLadder β x = 2 ↔ β = 1 / 2 := by
  have hx0 : 0 < x := by linarith
  constructor
  · intro h
    unfold pairLadder at h
    have hA : 0 < x ^ (2 * β - 1) := Real.rpow_pos_of_pos hx0 _
    have hm := pair_mul β hx0
    have h1 : (x ^ (2 * β - 1) - 1) ^ 2 = 0 := by
      have : x ^ (2 * β - 1) * (x ^ (2 * β - 1) + x ^ (1 - 2 * β) - 2) = (x ^ (2 * β - 1) - 1) ^ 2 := by
        linear_combination hm
      rw [← this, h]; ring
    have hA1 : x ^ (2 * β - 1) = 1 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
    have hl : Real.log (x ^ (2 * β - 1)) = (2 * β - 1) * Real.log x := Real.log_rpow hx0 _
    rw [hA1, Real.log_one] at hl
    have hlx : 0 < Real.log x := Real.log_pos hx
    rcases mul_eq_zero.mp hl.symm with h0 | h0
    · linarith
    · linarith
  · intro h
    subst h
    unfold pairLadder
    norm_num

/-- A pair is on rung `m` at the scale `x` when its ratio `x^{2β−1}` is `φ^{2m}`. -/
def OnRung (β x m : ℝ) : Prop := x ^ (2 * β - 1) = φ ^ (2 * m)

/-- The ladder value on rung `m` is `φ^{2m} + φ^{−2m}`. -/
theorem pairLadder_of_onRung {β x m : ℝ} (hx : 0 < x) (h : OnRung β x m) :
    pairLadder β x = φ ^ (2 * m) + φ ^ (-(2 * m)) := by
  unfold pairLadder
  have h2 : x ^ (1 - 2 * β) = (x ^ (2 * β - 1))⁻¹ := by
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  rw [h2, h, Real.rpow_neg Real.goldenRatio_pos.le]

/-- Rung 0 is the line: for `x > 1` a pair is on rung 0 iff `β = ½`. -/
theorem onRung_zero_iff (β : ℝ) {x : ℝ} (hx : 1 < x) : OnRung β x 0 ↔ β = 1 / 2 := by
  have hx0 : 0 < x := by linarith
  unfold OnRung
  rw [mul_zero, Real.rpow_zero]
  constructor
  · intro h
    have hl : Real.log (x ^ (2 * β - 1)) = (2 * β - 1) * Real.log x := Real.log_rpow hx0 _
    rw [h, Real.log_one] at hl
    have hlx : 0 < Real.log x := Real.log_pos hx
    rcases mul_eq_zero.mp hl.symm with h0 | h0
    · linarith
    · linarith
  · intro h
    subst h
    norm_num

/-- Squaring the scale doubles the rung. -/
theorem onRung_double {β x m : ℝ} (hx : 0 < x) (h : OnRung β x m) : OnRung β (x ^ 2) (2 * m) := by
  unfold OnRung at h ⊢
  rw [sq_rpow _ hx, h, ← Real.rpow_add Real.goldenRatio_pos]
  congr 1; ring

/-- The doubling orbit: a pair on rung `m` at the scale `x` is on rung `2^j m` at the scale `x^(2^j)`. -/
theorem onRung_iterate {β x m : ℝ} (hx : 0 < x) (h : OnRung β x m) (j : ℕ) :
    OnRung β (x ^ 2 ^ j) (2 ^ j * m) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have e1 : x ^ 2 ^ (j + 1) = (x ^ 2 ^ j) ^ 2 := by rw [pow_succ, pow_mul]
    have h2 := onRung_double (pow_pos hx _) ih
    rw [e1]
    have e2 : (2 : ℝ) ^ (j + 1) * m = 2 * (2 ^ j * m) := by rw [pow_succ]; ring
    rw [e2]
    exact h2

/-- The rungs 3, 6, 12, 24, 48: a pair on rung 3 at the scale `x` is on rungs 6, 12, 24, 48 at `x², x⁴, x⁸, x¹⁶`. -/
theorem rungs {β x : ℝ} (hx : 0 < x) (h : OnRung β x 3) :
    OnRung β (x ^ 2) 6 ∧ OnRung β (x ^ 4) 12 ∧ OnRung β (x ^ 8) 24 ∧ OnRung β (x ^ 16) 48 := by
  have h1 := onRung_iterate hx h 1
  have h2 := onRung_iterate hx h 2
  have h3 := onRung_iterate hx h 3
  have h4 := onRung_iterate hx h 4
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ## 4. The square root as a division by the copies -/

/-- An excess `E ≤ x^{1+ε}` carried once by an object of multiplicity `m ≥ x^{1/2−ε}` is at most `x^{1/2+2ε}` per
copy. On the proof path it is the count of the Stepanov step: `RH.GzAuxiliary.exists_aux_rounding_once` pays the
rounding `θ(x)` once for all `m` copies, and the doors divide the excess by `m`. -/
theorem per_copy_sqrt {x E m ε : ℝ} (hx : 0 < x) (hE : E ≤ x ^ (1 + ε)) (hm : x ^ ((1 : ℝ) / 2 - ε) ≤ m) :
    E / m ≤ x ^ ((1 : ℝ) / 2 + 2 * ε) := by
  have hm0 : 0 < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hm
  rw [div_le_iff₀ hm0]
  calc E ≤ x ^ (1 + ε) := hE
    _ = x ^ ((1 : ℝ) / 2 + 2 * ε) * x ^ ((1 : ℝ) / 2 - ε) := by
        rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ x ^ ((1 : ℝ) / 2 + 2 * ε) * m :=
        mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hx.le _)

end RH.ChessboardRungs
