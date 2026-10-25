/-
# LevelTraceIdentity167Ext — nine data instances of Eichler's trace formula at level 167

Kernel-checked (`decide`, pure trio — no `axiom`, no `sorry`, no `native_decide`)
data instances of Eichler's trace formula for Brandt matrices at level 167,

  `Tr B_167(m) = Σ_{s² ≤ 4m} H_167(4m − s²)`,  `H_167(N) = H(N)·(1 − χ_167(−N))/2`
  (edge case `H_167(0) = (167−1)/24 = 83/12`),

for every Hecke index `m ∈ {2, 3, 4, 5, 6, 7, 9, 10, 15}` the tree carries as an
explicit matrix (`ClassicalRH.BrandtData.B167` = `B(2)`,
`ClassicalRH.HeckeComposition.B3, B4, B5, B6, B7, B9, B10, B15`), verified
exactly in Sage (`sage/276_brandt_traces_class_numbers_167.sage`, receipt
`sage/_out/276_brandt_traces_class_numbers_167.json`, all nine `pass = true`).

`ClassNumberComb.hurwitzH` is a literal Hurwitz-class-number table for `N ≤ 20`
only; this file extends it to `hurwitzH60`, carrying every `N ≤ 60` that occurs
across the nine identities (`hurwitzH60_eq_of_le` proves agreement on the
overlap). The level weight `hp167` makes the perfect-square edge case
(`N = 0`, at `m = 4, s = ±4` and `m = 9, s = ±6`) explicit: it is the Eisenstein
weight `83/12`, not the naive `hurwitzH60 0 · (1 − χ)/2 = −1/24`.
-/
import ClassicalRH.HeckeComposition
import ClassicalRH.Confluence.LevelTraceIdentity167
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace ClassicalRH.Confluence.LevelTraceIdentity167Ext

open ClassicalRH.Confluence.LevelTraceIdentity167
open ClassicalRH.Confluence
open ClassicalRH.HeckeComposition (B3 B4 B5 B6 B7 B9 B10 B15)
open ClassicalRH.BrandtData (B167)

/-! ## §1. `hurwitzH60` — the Hurwitz class-number table extended to `N ≤ 60` -/

/-- Hurwitz class numbers `H(N)` for every `N ≤ 60` that occurs across the nine
level-167 trace identities at Hecke indices `m ∈ {2,3,4,5,6,7,9,10,15}` (plus
`H(0) = −1/12` for compatibility with `ClassNumberComb.hurwitzH`); `0`
elsewhere. Agrees with `ClassNumberComb.hurwitzH` on its literal domain
`N ≤ 20` (`hurwitzH60_eq_of_le`); extends past its cutoff. -/
def hurwitzH60 : ℕ → ℚ :=
  fun N =>
    if N = 0 then -1/12 else
    if N = 3 then 1/3 else
    if N = 4 then 1/2 else
    if N = 7 then 1 else
    if N = 8 then 1 else
    if N = 11 then 1 else
    if N = 12 then 4/3 else
    if N = 15 then 2 else
    if N = 16 then 3/2 else
    if N = 19 then 1 else
    if N = 20 then 2 else
    if N = 23 then 3 else
    if N = 24 then 2 else
    if N = 27 then 4/3 else
    if N = 28 then 2 else
    if N = 31 then 3 else
    if N = 32 then 3 else
    if N = 35 then 2 else
    if N = 36 then 5/2 else
    if N = 39 then 4 else
    if N = 40 then 2 else
    if N = 44 then 4 else
    if N = 51 then 2 else
    if N = 56 then 4 else
    if N = 59 then 3 else
    if N = 60 then 4 else 0

/-- `hurwitzH60` agrees with `ClassNumberComb.hurwitzH` on its literal domain
`N ≤ 20`. -/
theorem hurwitzH60_eq_of_le : ∀ N, N ≤ 20 → hurwitzH60 N = ClassNumberComb.hurwitzH N := by
  intro N hN
  interval_cases N <;> simp [hurwitzH60, ClassNumberComb.hurwitzH]

/-! ## §2. The Legendre facts `χ₁₆₇(−N)` for every `N` occurring across the nine identities -/

theorem chi_neg_3 : legendreSym 167 (-3) = -1 := by norm_num
theorem chi_neg_4 : legendreSym 167 (-4) = -1 := by norm_num
theorem chi_neg_7 : legendreSym 167 (-7) = -1 := by norm_num
theorem chi_neg_8 : legendreSym 167 (-8) = -1 := by norm_num
theorem chi_neg_11 : legendreSym 167 (-11) = -1 := by norm_num
theorem chi_neg_12 : legendreSym 167 (-12) = -1 := by norm_num
theorem chi_neg_15 : legendreSym 167 (-15) = 1 := by norm_num
theorem chi_neg_16 : legendreSym 167 (-16) = -1 := by norm_num
theorem chi_neg_19 : legendreSym 167 (-19) = -1 := by norm_num
theorem chi_neg_20 : legendreSym 167 (-20) = 1 := by norm_num
theorem chi_neg_23 : legendreSym 167 (-23) = 1 := by norm_num
theorem chi_neg_24 : legendreSym 167 (-24) = -1 := by norm_num
theorem chi_neg_27 : legendreSym 167 (-27) = -1 := by norm_num
theorem chi_neg_28 : legendreSym 167 (-28) = -1 := by norm_num
theorem chi_neg_31 : legendreSym 167 (-31) = -1 := by norm_num
theorem chi_neg_32 : legendreSym 167 (-32) = -1 := by norm_num
theorem chi_neg_35 : legendreSym 167 (-35) = 1 := by norm_num
theorem chi_neg_36 : legendreSym 167 (-36) = -1 := by norm_num
theorem chi_neg_39 : legendreSym 167 (-39) = 1 := by norm_num
theorem chi_neg_40 : legendreSym 167 (-40) = 1 := by norm_num
theorem chi_neg_44 : legendreSym 167 (-44) = -1 := by norm_num
theorem chi_neg_51 : legendreSym 167 (-51) = 1 := by norm_num
theorem chi_neg_56 : legendreSym 167 (-56) = -1 := by norm_num
theorem chi_neg_59 : legendreSym 167 (-59) = 1 := by norm_num
theorem chi_neg_60 : legendreSym 167 (-60) = 1 := by norm_num

/-! ## §3. The level-167 Hurwitz weight `hp167`, edge case explicit -/

/-- `H_167(N)`: the Eichler trace-formula weight at level 167, with the
perfect-square edge case `N = 0` (weight `(167−1)/24 = 83/12`, NOT the naive
`hurwitzH60 0 · (1 − χ)/2 = −1/24`) made explicit. -/
def hp167 (N : ℕ) : ℚ :=
  if N = 0 then 83/12 else hurwitzH60 N * (1 - (legendreSym 167 (-(N : ℤ)) : ℚ)) / 2

theorem hp167_zero : hp167 0 = 83/12 := by simp [hp167]

theorem hp167_3 : hp167 3 = 1/3 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_3]
theorem hp167_4 : hp167 4 = 1/2 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_4]
theorem hp167_7 : hp167 7 = 1 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_7]
theorem hp167_8 : hp167 8 = 1 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_8]
theorem hp167_11 : hp167 11 = 1 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_11]
theorem hp167_12 : hp167 12 = 4/3 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_12]
theorem hp167_15 : hp167 15 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_15]
theorem hp167_16 : hp167 16 = 3/2 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_16]
theorem hp167_19 : hp167 19 = 1 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_19]
theorem hp167_20 : hp167 20 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_20]
theorem hp167_23 : hp167 23 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_23]
theorem hp167_24 : hp167 24 = 2 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_24]
theorem hp167_27 : hp167 27 = 4/3 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_27]
theorem hp167_28 : hp167 28 = 2 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_28]
theorem hp167_31 : hp167 31 = 3 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_31]
theorem hp167_32 : hp167 32 = 3 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_32]
theorem hp167_35 : hp167 35 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_35]
theorem hp167_36 : hp167 36 = 5/2 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_36]
theorem hp167_39 : hp167 39 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_39]
theorem hp167_40 : hp167 40 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_40]
theorem hp167_44 : hp167 44 = 4 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_44]
theorem hp167_51 : hp167 51 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_51]
theorem hp167_56 : hp167 56 = 4 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_56]
theorem hp167_59 : hp167 59 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_59]
theorem hp167_60 : hp167 60 = 0 := by rw [hp167]; norm_num [hurwitzH60, chi_neg_60]

/-! ## §4. The nine traces (kernel `decide` on the literal matrices)

`m = 2` reuses `LevelTraceIdentity167.trace_B167 : B167.trace = 4` — not
re-declared. -/

theorem trace_B3 : B3.trace = 6 := by decide
theorem trace_B4 : B4.trace = 20 := by decide
theorem trace_B5 : B5.trace = 8 := by decide
theorem trace_B6 : B6.trace = 4 := by decide
theorem trace_B7 : B7.trace = 14 := by decide
theorem trace_B9 : B9.trace = 27 := by decide
theorem trace_B10 : B10.trace = 16 := by decide
theorem trace_B15 : B15.trace = 22 := by decide

/-! ## §5. The nine level-trace identities, `s`-indexed -/

set_option maxHeartbeats 4000000 in
/-- **m = 2**: `Tr B₂(167) = Σ_{s=-2}^{2} H₁₆₇(8 − s²)`. -/
theorem trace_eq_level_sum_2 :
    (B167.trace : ℚ) =
      ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), hp167 (8 - s ^ 2).toNat := by
  rw [trace_B167]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_4, hp167_7, hp167_8]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 3**: `Tr B₃(167) = Σ_{s=-3}^{3} H₁₆₇(12 − s²)`. -/
theorem trace_eq_level_sum_3 :
    (B3.trace : ℚ) =
      ∑ s ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ), hp167 (12 - s ^ 2).toNat := by
  rw [trace_B3]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_3, hp167_8, hp167_11, hp167_12]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 4**: `Tr B₄(167) = Σ_{s=-4}^{4} H₁₆₇(16 − s²)` — carries the
perfect-square edge term at `s = ±4` (`H₁₆₇(0) = 83/12`). -/
theorem trace_eq_level_sum_4 :
    (B4.trace : ℚ) =
      ∑ s ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ), hp167 (16 - s ^ 2).toNat := by
  rw [trace_B4]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_zero, hp167_7, hp167_12, hp167_15, hp167_16]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 5**: `Tr B₅(167) = Σ_{s=-4}^{4} H₁₆₇(20 − s²)`. -/
theorem trace_eq_level_sum_5 :
    (B5.trace : ℚ) =
      ∑ s ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ), hp167 (20 - s ^ 2).toNat := by
  rw [trace_B5]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_4, hp167_11, hp167_16, hp167_19, hp167_20]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 6**: `Tr B₆(167) = Σ_{s=-4}^{4} H₁₆₇(24 − s²)`. -/
theorem trace_eq_level_sum_6 :
    (B6.trace : ℚ) =
      ∑ s ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ), hp167 (24 - s ^ 2).toNat := by
  rw [trace_B6]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_8, hp167_15, hp167_20, hp167_23, hp167_24]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 7**: `Tr B₇(167) = Σ_{s=-5}^{5} H₁₆₇(28 − s²)`. -/
theorem trace_eq_level_sum_7 :
    (B7.trace : ℚ) =
      ∑ s ∈ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ), hp167 (28 - s ^ 2).toNat := by
  rw [trace_B7]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_3, hp167_12, hp167_19, hp167_24, hp167_27, hp167_28]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 9**: `Tr B₉(167) = Σ_{s=-6}^{6} H₁₆₇(36 − s²)` — carries the
perfect-square edge term at `s = ±6` (`H₁₆₇(0) = 83/12`). -/
theorem trace_eq_level_sum_9 :
    (B9.trace : ℚ) =
      ∑ s ∈ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} : Finset ℤ),
        hp167 (36 - s ^ 2).toNat := by
  rw [trace_B9]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_zero, hp167_11, hp167_20, hp167_27, hp167_32, hp167_35,
    hp167_36]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 10**: `Tr B₁₀(167) = Σ_{s=-6}^{6} H₁₆₇(40 − s²)`. -/
theorem trace_eq_level_sum_10 :
    (B10.trace : ℚ) =
      ∑ s ∈ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} : Finset ℤ),
        hp167 (40 - s ^ 2).toNat := by
  rw [trace_B10]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_4, hp167_15, hp167_24, hp167_31, hp167_36, hp167_39,
    hp167_40]
  norm_num

set_option maxHeartbeats 4000000 in
/-- **m = 15**: `Tr B₁₅(167) = Σ_{s=-7}^{7} H₁₆₇(60 − s²)`. -/
theorem trace_eq_level_sum_15 :
    (B15.trace : ℚ) =
      ∑ s ∈ ({-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ),
        hp167 (60 - s ^ 2).toNat := by
  rw [trace_B15]
  norm_num [Finset.sum_insert, Finset.mem_insert]
  simp only [Int.reduceToNat, hp167_11, hp167_24, hp167_35, hp167_44, hp167_51, hp167_56,
    hp167_59, hp167_60]
  norm_num

/-! ## §6. The nine instances, together -/

/-- **The level-167 Eichler trace formula, nine kernel-checked data instances**:
`Tr B_167(m) = Σ_{s² ≤ 4m} H_167(4m − s²)` for every Hecke index
`m ∈ {2, 3, 4, 5, 6, 7, 9, 10, 15}` the tree carries as an explicit Brandt
matrix — the first data brick of Eichler's trace formula in Lean. -/
theorem level_trace_identity_167_nine :
    (B167.trace : ℚ) = ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), hp167 (8 - s ^ 2).toNat ∧
    (B3.trace : ℚ) = ∑ s ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ), hp167 (12 - s ^ 2).toNat ∧
    (B4.trace : ℚ) =
      ∑ s ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ), hp167 (16 - s ^ 2).toNat ∧
    (B5.trace : ℚ) =
      ∑ s ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ), hp167 (20 - s ^ 2).toNat ∧
    (B6.trace : ℚ) =
      ∑ s ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ), hp167 (24 - s ^ 2).toNat ∧
    (B7.trace : ℚ) =
      ∑ s ∈ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ), hp167 (28 - s ^ 2).toNat ∧
    (B9.trace : ℚ) =
      ∑ s ∈ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} : Finset ℤ),
        hp167 (36 - s ^ 2).toNat ∧
    (B10.trace : ℚ) =
      ∑ s ∈ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} : Finset ℤ),
        hp167 (40 - s ^ 2).toNat ∧
    (B15.trace : ℚ) =
      ∑ s ∈ ({-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ),
        hp167 (60 - s ^ 2).toNat :=
  ⟨trace_eq_level_sum_2, trace_eq_level_sum_3, trace_eq_level_sum_4, trace_eq_level_sum_5,
    trace_eq_level_sum_6, trace_eq_level_sum_7, trace_eq_level_sum_9, trace_eq_level_sum_10,
    trace_eq_level_sum_15⟩

end ClassicalRH.Confluence.LevelTraceIdentity167Ext
