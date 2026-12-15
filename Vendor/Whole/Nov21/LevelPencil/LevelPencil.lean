-- MOVED from intake/raw/plans_2026-11-21/level_pencil/LevelPencil.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.LevelJoin.HeckeTwoTrace

/-!
# LevelPencil: the levels' pencils summed over the level index

Tom, 2026-11-21: "Yes, build it" (the pencil at `q = 2` at each prime level, as its full trace less the photon, the
traces as coins by Eichler, summed over the levels with the Riesz weight, and what its nonnegativity says about `ζ`'s
prime sum).

At a prime level `p` the trace of the pencil `8 − T₂²` on the cusp space is `pencilRHSZ p / 12` (the record's
`RH.LevelJoin.HeckeTwo.pencilTrace_q` at the 58 certified levels: twelve times the pencil trace is
`5(p − 1) + 12 + 9(1 − χ₋₄) + 8(1 − χ₋₃) − 24(1 − χ₋₁₅) − 12(1 − χ₋₇)`).

* `pencilRHSZ_nonneg`: that count is `≥ 0` at every `q ≥ 2` from the characters' values alone (`≥ 5q − 65` for
  `q ≥ 13`): the traced pencil's nonnegativity needs no bound of Ramanujan.
* `levelSum_pencil`: summed over the primes `p ≤ x` with the Riesz weight, it is `5 Σ w (p − 1) − 7 Σ w` plus the
  `χ₋₄, χ₋₃, χ₋₁₅, χ₋₇` twisted sums; the untwisted `Σ w` is `ζ`'s Riesz prime sum.
* `levelSum_pencil_gz`: the same with `Σ w` written through the Guinand–Weil sum `Gz` of the record's level door
  (`riemannHypothesis_of_levelRiesz`).
* `gz_le_of_pencils`: the levels' pencils nonnegative give `7 Gz(x) ≤ 5 Σ w (p − 1) + (twisted) + 7·(prime powers) −
  7 x log x + 7(1 + γ) x`, unconditionally (by `pencilRHSZ_nonneg`).

On the proof path: the level-index route to the level door's one-sided bound on `Gz`; the bound obtained here is of size
`Σ_{p ≤ x} log p (x/p − 1)(p − 1) ≈ x²/2`, against the `x^{1/2+ε}` the door needs.
-/

set_option autoImplicit false
noncomputable section

namespace RH.LevelPencil

open RH.LevelJoin.HeckeTwo

/-- `χ₋₁₅` as a real function. -/
def chi15R (n : ℕ) : ℝ := (chi15mZ n : ℝ)

theorem chi4Z_bd (n : ℕ) : -1 ≤ chi4Z n ∧ chi4Z n ≤ 1 := by unfold chi4Z; split_ifs <;> norm_num
theorem chi3Z_bd (n : ℕ) : -1 ≤ chi3Z n ∧ chi3Z n ≤ 1 := by unfold chi3Z; split_ifs <;> norm_num
theorem chi7mZ_bd (n : ℕ) : -1 ≤ chi7mZ n ∧ chi7mZ n ≤ 1 := by unfold chi7mZ; split_ifs <;> norm_num
theorem chi15mZ_bd (n : ℕ) : -1 ≤ chi15mZ n ∧ chi15mZ n ≤ 1 := by unfold chi15mZ; split_ifs <;> norm_num

/-- Twelve times the cusp trace of the pencil is at least `5q − 65`. -/
theorem pencilRHSZ_ge (q : ℕ) : 5 * (q : ℤ) - 65 ≤ pencilRHSZ q := by
  unfold pencilRHSZ
  have h4 := chi4Z_bd q; have h3 := chi3Z_bd q; have h7 := chi7mZ_bd q; have h15 := chi15mZ_bd q
  linarith [h4.1, h4.2, h3.1, h3.2, h7.1, h7.2, h15.1, h15.2]

/-- **The traced pencil is nonnegative at every level from the characters alone.** For every `q ≥ 2`,
`0 ≤ pencilRHSZ q`; no bound of Ramanujan is used. -/
theorem pencilRHSZ_nonneg (q : ℕ) (hq : 2 ≤ q) : 0 ≤ pencilRHSZ q := by
  rcases lt_or_ge q 13 with h | h
  · interval_cases q <;> decide
  · have := pencilRHSZ_ge q
    have : (13 : ℤ) ≤ q := by exact_mod_cast h
    linarith

/-- The pencil count as a real function of the level. -/
def pencilR (p : ℕ) : ℝ := (pencilRHSZ p : ℝ)

theorem pencilR_eq (p : ℕ) : pencilR p = 5 * ((p : ℝ) - 1) - 7 - 9 * chi4R p - 8 * chi3R p + 24 * chi15R p
    + 12 * chi7m p := by
  unfold pencilR pencilRHSZ chi4R chi3R chi15R chi7m
  push_cast
  ring

/-- **The level sum of the pencils.** With the Riesz weight over the primes `p ≤ x`:
`Σ w · pencil = 5 Σ w (p − 1) − 7 Σ w − 9 Σ w χ₋₄ − 8 Σ w χ₋₃ + 24 Σ w χ₋₁₅ + 12 Σ w χ₋₇`. -/
theorem levelSum_pencil (x : ℝ) :
    levelSum x (rieszW x) pencilR = 5 * levelSum x (rieszW x) (fun p => (p : ℝ) - 1)
      - 7 * levelSum x (rieszW x) (fun _ => 1) - 9 * levelSum x (rieszW x) chi4R - 8 * levelSum x (rieszW x) chi3R
      + 24 * levelSum x (rieszW x) chi15R + 12 * levelSum x (rieszW x) chi7m := by
  unfold levelSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pencilR_eq]
  ring

/-- `ζ`'s Riesz prime sum through the Guinand–Weil sum: `Σ_{p ≤ x} log p (x/p − 1) = Gz(x) − (prime powers) + x log x −
(1 + γ) x`. -/
theorem levelSum_one_eq_gz (x : ℝ) :
    levelSum x (rieszW x) (fun _ => 1) = RH.GzDoor.Gz x - powersRiesz x + x * Real.log x
      - (1 + Real.eulerMascheroniConstant) * x := by
  have h := Sz_eq_levelSum x
  unfold RH.GzDoor.Gz
  linarith

/-- **The level sum of the pencils through `Gz`.** -/
theorem levelSum_pencil_gz (x : ℝ) :
    levelSum x (rieszW x) pencilR = 5 * levelSum x (rieszW x) (fun p => (p : ℝ) - 1)
      - 7 * (RH.GzDoor.Gz x - powersRiesz x + x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)
      - 9 * levelSum x (rieszW x) chi4R - 8 * levelSum x (rieszW x) chi3R
      + 24 * levelSum x (rieszW x) chi15R + 12 * levelSum x (rieszW x) chi7m := by
  rw [levelSum_pencil, levelSum_one_eq_gz]

theorem rieszW_nonneg {x : ℝ} {p : ℕ} (hp : p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) : 0 ≤ rieszW x p := by
  obtain ⟨hI, hpr⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hpx : (p : ℝ) ≤ x := by
    have h0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (lt_of_lt_of_le hpr.pos h2)
    have hx : 0 ≤ x := by
      by_contra hx; push Not at hx; rw [Nat.floor_eq_zero.2 (by linarith)] at h0; simp at h0
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le hx)
  unfold rieszW
  refine mul_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) ?_
  rw [sub_nonneg, le_div_iff₀ hp0]
  linarith

/-- The level sum of the pencils is nonnegative (every term is, by `pencilRHSZ_nonneg`). -/
theorem levelSum_pencil_nonneg (x : ℝ) : 0 ≤ levelSum x (rieszW x) pencilR := by
  unfold levelSum
  refine Finset.sum_nonneg fun p hp => mul_nonneg (rieszW_nonneg hp) ?_
  have := pencilRHSZ_nonneg p (Finset.mem_filter.1 hp).2.two_le
  unfold pencilR
  exact_mod_cast this

/-- **What the levels' pencils give on the Guinand–Weil sum.** Unconditionally,
`7 Gz(x) ≤ 5 Σ w (p − 1) − 9 Σ w χ₋₄ − 8 Σ w χ₋₃ + 24 Σ w χ₋₁₅ + 12 Σ w χ₋₇ + 7 (prime powers) − 7 x log x + 7(1 + γ)x`:
a one-sided bound on `Gz` whose leading term is `5 Σ_{p ≤ x} log p (x/p − 1)(p − 1)`. -/
theorem gz_le_of_pencils (x : ℝ) :
    7 * RH.GzDoor.Gz x ≤ 5 * levelSum x (rieszW x) (fun p => (p : ℝ) - 1)
      - 9 * levelSum x (rieszW x) chi4R - 8 * levelSum x (rieszW x) chi3R
      + 24 * levelSum x (rieszW x) chi15R + 12 * levelSum x (rieszW x) chi7m
      + 7 * powersRiesz x - 7 * (x * Real.log x) + 7 * ((1 + Real.eulerMascheroniConstant) * x) := by
  have h0 := levelSum_pencil_nonneg x
  rw [levelSum_pencil_gz] at h0
  linarith

end RH.LevelPencil
