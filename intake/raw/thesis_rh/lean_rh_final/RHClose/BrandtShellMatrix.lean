/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.HomShellArithmetic167
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases

/-!
# The Brandt shell matrix as a total function of the index

The tree carries eleven *literal* Brandt matrices at level 167 and no more, so
`RHClose.HeckeLOperator.HeckeTower.T : ℕ → Matrix (Fin H) (Fin H) ℤ` has no inhabitant and every
close quantified over a tower is vacuously true.  This file removes the finiteness: it builds
`brandtShellMatrix : ℕ → Matrix ClassIndex ClassIndex ℚ`, defined at **every** index `n`, and
identifies it with the stored literal at the indices where literals exist.

The construction is the observation that `RHClose.quadraticShell` is already target-parametric:
`September06HomShellFinite167Core` instantiates it at the single literal target `4`, but nothing in
`QuadraticShellBound` depends on that choice.  What is genuinely `n`-dependent is only the
coordinate box, and `coordinate_sq_bound_of_scaled_inverse` says a box of radius `≈ √(R·target/167)`
always suffices.  `shellBound` is that radius, as an integer square root; `shellBound_cutoff` proves
the cutoff for all `n` at once.  The Gram data (`hessian`, `scaledInverse`, `homBasis`,
`latticeNorm`) is norm-independent, so the same 225 saved lattices serve every index.

## What is proved

* `shellBound_cutoff` — the box radius works at **every** `n` (elementary arithmetic, with no
  quaternion theory).
* `mem_shell_iff` — membership in the finite box is *exactly* `quadraticValue = 2n`;
  `mem_shell_iff_normalizedReducedNorm` restates this as normalized reduced norm `n`.
* `brandtShellMatrix_two_eq_B167` — at `n = 2` the definition reproduces the stored literal
  `ClassicalRH.BrandtData.B167`.
* `brandtShellMatrix_one` — at `n = 1` it is the identity matrix.

## What is not proved, and why

The entries are `ℚ`, not `ℤ`: that `2·w_j` divides the shell count is the unit-group fact
(`ShellDivisibility` below), which no tree carries.  `ShellMultiplicative`, `ShellRecursion`,
`ShellCommute`, `ShellWardPrime` are stated as named `Prop`s only — each needs quaternion
order/ideal arithmetic (composition of ideal classes) present in neither corpus nor Mathlib.
Nothing here is an axiom and nothing here is `sorry`.

Rebuild rule (searched 2026-09-15).  Stood on, in this tree: `RHClose/QuadraticShellBound.lean`
(`quadraticShell`, `integerBox`, `coordinate_sq_bound_of_scaled_inverse`,
`mem_quadraticShell_iff_of_scaled_inverse`), `RHClose/HomShellData167.lean` (`hessian`,
`scaledInverse`, `hessian_symmetric`, `hessian_mul_scaledInverse`, `scaledInverse_diagonal_pos`,
`coordinateBound`, `coordinateBound_tight`), `RHClose/September06HomShellFinite167Core.lean`
(`homShell`, `mem_homShell_iff`, `hessian_quadraticValue_nonneg`),
`RHClose/HomShellFinite167.lean` (`homShell_card_eq_brandt`),
`RHClose/HomShellArithmetic167.lean` (`normalizedReducedNorm`,
`normalizedReducedNorm_eq_quadraticValue_div_two`), `ClassicalRH/BrandtData.lean` (`B167`,
`eichlerWeights`, `eichlerWeights_pos`).  Mathlib: `Nat.sqrt`, `Nat.lt_succ_sqrt'`,
`Finset.filter`, `Finset.Icc`, `Finset.card`.  Searched and absent (no shell-counting reduction to
reuse): SpherePacking carries `thetaCoeff`, `minShell`, `latticeShell4` (Dim24 Niemeier / BS81) but
all are `Set` / `Submodule ℤ ℝ²⁴` objects over the reals with no integral finite-box enumeration;
`ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` contain no `quadraticShell`,
`shellCard`, `brandtShellMatrix`, `shellBound`, nor any index-parametric Brandt matrix.  Terms
swept: quadraticShell, latticePoint, representationNumber, thetaSeries, numberOfRepresentations,
shellCount, brandtShell, shellCard, brandtMatrix, homShell, reducedNorm, eichler, Gram,
quadraticForm, quadraticValue.
-/

namespace RHClose.BrandtShellMatrix

open scoped BigOperators Matrix
open Matrix
open RHClose.HomShellData167
open RHClose.HomShellFinite167

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## §1 A coordinate bound as a function of the index -/

/-- The largest diagonal entry of `scaledInverse i j k k` in each coordinate `k`, read off the
225 saved matrices.  Only an upper bound is needed; `scaledInverse_le_maxDiag` certifies it. -/
def maxDiag : Coordinate → ℕ := ![1068, 1504, 1570, 2048]

/-- Every saved scaled-inverse diagonal entry is dominated by `maxDiag`. -/
theorem scaledInverse_le_maxDiag : ∀ i j k, scaledInverse i j k k ≤ (maxDiag k : ℤ) := by decide

/-- **The shell bound at index `n`**: an integer square root of `2·n·maxDiag k / 167`.

This is the function the eleven literals lacked.  `coordinateBound` in `HomShellData167` is the
`n = 2` row of exactly this construction, stored as data; here it is computed. -/
def shellBound (n : ℕ) : Coordinate → ℤ := fun k => (Nat.sqrt ((2 * n * maxDiag k) / 167) : ℤ)

theorem shellBound_nonneg (n : ℕ) (k : Coordinate) : 0 ≤ shellBound n k := Int.natCast_nonneg _

/-- **The cutoff, at every index `n`.**  Elementary arithmetic on `Nat.sqrt`: no quaternion
theory, and no appeal to the stored `n = 2` bounds. -/
theorem shellBound_cutoff (n : ℕ) (i j : ClassIndex) (k : Coordinate) :
    scaledInverse i j k k * (2 * n) < 167 * (shellBound n k + 1) ^ 2 := by
  set q : ℕ := 2 * n * maxDiag k with hq
  have h1 : q / 167 < (Nat.sqrt (q / 167) + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (q / 167)
  have h2 : q < 167 * (Nat.sqrt (q / 167) + 1) ^ 2 := by
    calc q < 167 * (q / 167 + 1) := by omega
      _ ≤ 167 * (Nat.sqrt (q / 167) + 1) ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have hZ : (q : ℤ) < 167 * (shellBound n k + 1) ^ 2 := by
    have := (Nat.cast_lt (α := ℤ)).mpr h2
    simpa [shellBound, hq] using this
  have hle : scaledInverse i j k k * (2 * n) ≤ (q : ℤ) := by
    have h := scaledInverse_le_maxDiag i j k
    have hnn : (0 : ℤ) ≤ 2 * n := by positivity
    calc scaledInverse i j k k * (2 * n) ≤ (maxDiag k : ℤ) * (2 * n) :=
          mul_le_mul_of_nonneg_right h hnn
      _ = (q : ℤ) := by push_cast [hq]; ring
  exact lt_of_le_of_lt hle hZ

/-! ## §2 The shell at index `n`, and its completeness -/

/-- The cardinality of the finite coefficient box at index `n`, filtered by `zᵀHz = 2n`. -/
def shellCard (n : ℕ) (i j : ClassIndex) : ℕ :=
  (RHClose.quadraticShell (hessian i j) (2 * n) (shellBound n)).card

/-- **Completeness at every index.**  The finite box loses no integral vector on the shell:
membership is *exactly* the shell equation. -/
theorem mem_shell_iff (n : ℕ) (i j : ClassIndex) (z : Coordinate → ℤ) :
    z ∈ RHClose.quadraticShell (hessian i j) (2 * n) (shellBound n) ↔
      RHClose.quadraticValue (hessian i j) z = 2 * n := by
  apply RHClose.mem_quadraticShell_iff_of_scaled_inverse
      (hessian i j) (scaledInverse i j) 167 (2 * n) (shellBound n) z
  · intro k l; simpa using congrFun (congrFun (hessian_symmetric i j) l) k
  · exact hessian_mul_scaledInverse i j
  · exact hessian_quadraticValue_nonneg i j
  · norm_num
  · exact scaledInverse_diagonal_pos i j
  · exact fun k => shellBound_nonneg n k
  · intro k; simpa [mul_comm] using shellBound_cutoff n i j k

/-- The arithmetic reading: the index-`n` shell is exactly the normalized-reduced-norm-`n`
coefficient vectors, via `normalizedReducedNorm_eq_quadraticValue_div_two`. -/
theorem mem_shell_iff_normalizedReducedNorm (n : ℕ) (i j : ClassIndex) (z : Coordinate → ℤ) :
    z ∈ RHClose.quadraticShell (hessian i j) (2 * n) (shellBound n) ↔
      RHClose.HomShellArithmetic167.normalizedReducedNorm i j z = (n : ℚ) := by
  rw [mem_shell_iff n i j z,
    RHClose.HomShellArithmetic167.normalizedReducedNorm_eq_quadraticValue_div_two]
  constructor
  · intro h; rw [h]; push_cast; ring
  · intro h
    have hQ : (RHClose.quadraticValue (hessian i j) z : ℚ) = 2 * (n : ℚ) := by linarith
    exact_mod_cast hQ

/-! ## §3 The matrix -/

/-- **The Brandt shell matrix at index `n`.**

Entries are rational: the shell count is divided by the Eichler target weight `2·w_j`.  That the
division is exact is `ShellDivisibility`, the unit-group fact, which is *not* assumed here. -/
def brandtShellMatrix (n : ℕ) : Matrix ClassIndex ClassIndex ℚ :=
  Matrix.of fun i j =>
    (shellCard n i j : ℚ) / (2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ))

@[simp] theorem brandtShellMatrix_apply (n : ℕ) (i j : ClassIndex) :
    brandtShellMatrix n i j =
      (shellCard n i j : ℚ) / (2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ)) := rfl

theorem eichlerWeights_den_pos (j : ClassIndex) :
    (0 : ℚ) < 2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ) := by
  have h := ClassicalRH.BrandtData.eichlerWeights_pos j
  have hq : (0 : ℚ) < (ClassicalRH.BrandtData.eichlerWeights j : ℚ) := by exact_mod_cast h
  linarith

/-! ## §4 Nonnegativity -/

/-- Entries are nonnegative: a cardinality over a positive weight. -/
theorem brandtShellMatrix_nonneg (n : ℕ) (i j : ClassIndex) : 0 ≤ brandtShellMatrix n i j := by
  rw [brandtShellMatrix_apply]
  exact div_nonneg (by positivity) (le_of_lt (eichlerWeights_den_pos j))

/-! ## §5 The `n = 2` anchor

The box at `n = 2` is *not* the stored `coordinateBound`; it is wider.  That is harmless, and is
the point of completeness: two complete boxes filter to the same `Finset`, so comparing them needs
no enumeration at all. -/

/-- The computed `n = 2` shell is the stored literal shell. -/
theorem shell_two_eq_homShell (i j : ClassIndex) :
    RHClose.quadraticShell (hessian i j) (2 * ((2 : ℕ) : ℤ)) (shellBound 2) = homShell i j := by
  ext z
  rw [mem_shell_iff 2 i j z, mem_homShell_iff i j z]
  norm_num

theorem shellCard_two (i j : ClassIndex) :
    (shellCard 2 i j : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights j * ClassicalRH.BrandtData.B167 i j := by
  show ((RHClose.quadraticShell (hessian i j) (2 * ((2 : ℕ) : ℤ)) (shellBound 2)).card : ℤ) = _
  rw [shell_two_eq_homShell i j]
  exact homShell_card_eq_brandt i j

/-- **The anchor.**  At `n = 2` the index-parametric definition agrees with the stored literal
`B₂(167)`. -/
theorem brandtShellMatrix_two_eq_B167 (i j : ClassIndex) :
    brandtShellMatrix 2 i j = (ClassicalRH.BrandtData.B167 i j : ℚ) := by
  have hden := eichlerWeights_den_pos j
  have h : (shellCard 2 i j : ℚ) =
      (ClassicalRH.BrandtData.B167 i j : ℚ) *
        (2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ)) := by
    have h0 := shellCard_two i j
    have h1 : (shellCard 2 i j : ℚ) =
        2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ) *
          (ClassicalRH.BrandtData.B167 i j : ℚ) := by exact_mod_cast h0
    rw [h1]; ring
  rw [brandtShellMatrix_apply, h, mul_div_assoc, div_self (ne_of_gt hden), mul_one]

/-! ## §6 The `n = 1` unit shell

`shellBound 1` is again wider than necessary, and `Nat.sqrt` does not reduce in the kernel (it is
well-founded recursive), so the counts are kernel-checked on an explicit tight box `unitBound` and
transported by completeness.  `unitBound i j k = ⌊√(2·scaledInverse i j k k / 167)⌋`, the per-pair
refinement of `shellBound 1`; its 8851 box points are checked row by row. -/

/-- Explicit tight `n = 1` coordinate box, per class pair. -/
def unitBound : ClassIndex → ClassIndex → Coordinate → ℤ :=
  ![![![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 0],
      ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 1]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0],
      ![1, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 0],
      ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 1]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 1],
      ![0, 1, 0, 1], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 1],
      ![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 0, 1, 2], ![0, 1, 1, 2]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![1, 1, 0, 1],
      ![1, 0, 1, 2], ![0, 1, 0, 1], ![1, 0, 1, 2], ![0, 2, 0, 2], ![0, 1, 1, 1],
      ![0, 1, 2, 2], ![0, 1, 0, 1], ![0, 2, 0, 2], ![1, 1, 0, 3], ![1, 2, 3, 3]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1],
      ![0, 1, 0, 1], ![1, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 1],
      ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 1], ![1, 0, 0, 2], ![0, 1, 0, 2]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1],
      ![0, 0, 1, 2], ![0, 0, 0, 1], ![1, 1, 0, 2], ![1, 0, 0, 2], ![0, 1, 0, 1],
      ![0, 1, 1, 2], ![0, 0, 1, 1], ![1, 2, 0, 2], ![2, 0, 0, 3], ![1, 2, 2, 3]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 1],
      ![0, 2, 0, 2], ![1, 0, 0, 1], ![0, 0, 0, 2], ![1, 0, 1, 2], ![0, 0, 1, 1],
      ![0, 1, 0, 2], ![0, 0, 0, 1], ![1, 2, 2, 2], ![0, 0, 2, 3], ![1, 2, 1, 3]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 1],
      ![0, 1, 1, 1], ![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![1, 0, 0, 1],
      ![0, 1, 0, 1], ![0, 0, 0, 1], ![1, 0, 0, 1], ![2, 1, 1, 2], ![0, 1, 0, 2]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 1],
      ![0, 1, 2, 2], ![1, 0, 0, 1], ![0, 1, 1, 2], ![1, 1, 0, 2], ![0, 1, 0, 1],
      ![1, 1, 0, 2], ![0, 1, 0, 1], ![0, 2, 1, 2], ![0, 1, 1, 3], ![0, 2, 0, 3]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1],
      ![1, 1, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 0, 0, 1],
      ![0, 1, 0, 1], ![1, 1, 0, 1], ![0, 0, 0, 1], ![1, 0, 0, 2], ![0, 2, 1, 2]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 1], ![1, 1, 1, 1],
      ![0, 2, 0, 2], ![0, 1, 0, 1], ![1, 2, 0, 2], ![3, 2, 2, 2], ![1, 0, 0, 1],
      ![1, 2, 1, 2], ![0, 0, 0, 1], ![1, 1, 0, 2], ![2, 1, 3, 3], ![0, 1, 1, 3]],
    ![![0, 0, 0, 0], ![1, 0, 0, 1], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 0, 1, 2],
      ![0, 1, 0, 3], ![0, 0, 0, 2], ![0, 0, 0, 3], ![0, 0, 2, 3], ![1, 1, 1, 2],
      ![0, 1, 1, 3], ![0, 0, 0, 2], ![1, 1, 3, 3], ![1, 0, 4, 4], ![0, 3, 0, 4]],
    ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 1], ![1, 1, 1, 2],
      ![0, 2, 3, 3], ![0, 1, 0, 2], ![0, 2, 2, 3], ![0, 2, 1, 3], ![0, 1, 0, 2],
      ![0, 2, 0, 3], ![1, 2, 1, 2], ![1, 1, 1, 3], ![1, 3, 0, 4], ![1, 4, 0, 4]]]

theorem unitBound_nonneg : ∀ i j k, 0 ≤ unitBound i j k := by decide

theorem unitBound_tight :
    ∀ i j k, 2 * scaledInverse i j k k < 167 * (unitBound i j k + 1) ^ 2 := by decide

/-- The tight `n = 1` box is complete for the shell equation `zᵀHz = 2`. -/
theorem mem_unitShell_iff (i j : ClassIndex) (z : Coordinate → ℤ) :
    z ∈ RHClose.quadraticShell (hessian i j) 2 (unitBound i j) ↔
      RHClose.quadraticValue (hessian i j) z = 2 := by
  apply RHClose.mem_quadraticShell_iff_of_scaled_inverse
      (hessian i j) (scaledInverse i j) 167 2 (unitBound i j) z
  · intro k l; simpa using congrFun (congrFun (hessian_symmetric i j) l) k
  · exact hessian_mul_scaledInverse i j
  · exact hessian_quadraticValue_nonneg i j
  · norm_num
  · exact scaledInverse_diagonal_pos i j
  · exact unitBound_nonneg i j
  · intro k; simpa [mul_comm] using unitBound_tight i j k

/-- The computed `n = 1` shell is the tight literal shell. -/
theorem shell_one_eq_unitShell (i j : ClassIndex) :
    RHClose.quadraticShell (hessian i j) (2 * ((1 : ℕ) : ℤ)) (shellBound 1) =
      RHClose.quadraticShell (hessian i j) 2 (unitBound i j) := by
  ext z
  rw [mem_shell_iff 1 i j z, mem_unitShell_iff i j z]
  norm_num

/-! ### The 15 kernel-checked rows

Split by row: all 225 pairs in a single `decide` exceeds the elaborator budget (measured — the
32591 points of the stored `coordinateBound` box time out past 300 s; these 8851 points cost
roughly two minutes when split by row). -/

private theorem unitShell_card_row0 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (0 : ClassIndex) j) 2
      (unitBound (0 : ClassIndex) j)).card : ℤ) =
      (if (0 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (0 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row1 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (1 : ClassIndex) j) 2
      (unitBound (1 : ClassIndex) j)).card : ℤ) =
      (if (1 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (1 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row2 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (2 : ClassIndex) j) 2
      (unitBound (2 : ClassIndex) j)).card : ℤ) =
      (if (2 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (2 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row3 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (3 : ClassIndex) j) 2
      (unitBound (3 : ClassIndex) j)).card : ℤ) =
      (if (3 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (3 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row4 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (4 : ClassIndex) j) 2
      (unitBound (4 : ClassIndex) j)).card : ℤ) =
      (if (4 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (4 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row5 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (5 : ClassIndex) j) 2
      (unitBound (5 : ClassIndex) j)).card : ℤ) =
      (if (5 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (5 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row6 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (6 : ClassIndex) j) 2
      (unitBound (6 : ClassIndex) j)).card : ℤ) =
      (if (6 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (6 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row7 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (7 : ClassIndex) j) 2
      (unitBound (7 : ClassIndex) j)).card : ℤ) =
      (if (7 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (7 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row8 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (8 : ClassIndex) j) 2
      (unitBound (8 : ClassIndex) j)).card : ℤ) =
      (if (8 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (8 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row9 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (9 : ClassIndex) j) 2
      (unitBound (9 : ClassIndex) j)).card : ℤ) =
      (if (9 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (9 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row10 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (10 : ClassIndex) j) 2
      (unitBound (10 : ClassIndex) j)).card : ℤ) =
      (if (10 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (10 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row11 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (11 : ClassIndex) j) 2
      (unitBound (11 : ClassIndex) j)).card : ℤ) =
      (if (11 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (11 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row12 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (12 : ClassIndex) j) 2
      (unitBound (12 : ClassIndex) j)).card : ℤ) =
      (if (12 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (12 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row13 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (13 : ClassIndex) j) 2
      (unitBound (13 : ClassIndex) j)).card : ℤ) =
      (if (13 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (13 : ClassIndex) else 0) := by decide

private theorem unitShell_card_row14 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (14 : ClassIndex) j) 2
      (unitBound (14 : ClassIndex) j)).card : ℤ) =
      (if (14 : ClassIndex) = j then
        2 * ClassicalRH.BrandtData.eichlerWeights (14 : ClassIndex) else 0) := by decide

/-- The unit shell has `2·w_i` points on the diagonal and none off it. -/
theorem unitShell_card : ∀ i j : ClassIndex,
    ((RHClose.quadraticShell (hessian i j) 2 (unitBound i j)).card : ℤ) =
      (if i = j then 2 * ClassicalRH.BrandtData.eichlerWeights i else 0) := by
  intro i
  fin_cases i
  exact unitShell_card_row0
  exact unitShell_card_row1
  exact unitShell_card_row2
  exact unitShell_card_row3
  exact unitShell_card_row4
  exact unitShell_card_row5
  exact unitShell_card_row6
  exact unitShell_card_row7
  exact unitShell_card_row8
  exact unitShell_card_row9
  exact unitShell_card_row10
  exact unitShell_card_row11
  exact unitShell_card_row12
  exact unitShell_card_row13
  exact unitShell_card_row14

theorem shellCard_one (i j : ClassIndex) :
    (shellCard 1 i j : ℤ) =
      (if i = j then 2 * ClassicalRH.BrandtData.eichlerWeights i else 0) := by
  show ((RHClose.quadraticShell (hessian i j) (2 * ((1 : ℕ) : ℤ)) (shellBound 1)).card : ℤ) = _
  rw [shell_one_eq_unitShell i j]
  exact unitShell_card i j

/-- **The unit index.**  `r_ii(1) = 2·w_i` and `r_ij(1) = 0` for `i ≠ j`, so the matrix is `1`. -/
theorem brandtShellMatrix_one : brandtShellMatrix 1 = 1 := by
  ext i j
  rw [brandtShellMatrix_apply, Matrix.one_apply]
  have hden := eichlerWeights_den_pos j
  by_cases hij : i = j
  · have h1 : (shellCard 1 i j : ℤ) = 2 * ClassicalRH.BrandtData.eichlerWeights j := by
      rw [shellCard_one i j, if_pos hij, hij]
    have h2 : (shellCard 1 i j : ℚ) = 2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ) := by
      exact_mod_cast h1
    rw [if_pos hij, h2, div_self (ne_of_gt hden)]
  · have h1 : (shellCard 1 i j : ℤ) = 0 := by rw [shellCard_one i j, if_neg hij]
    have h2 : (shellCard 1 i j : ℚ) = 0 := by exact_mod_cast h1
    rw [if_neg hij, h2, zero_div]

/-! ## §7 What a full Hecke tower would still need

Each of these is a genuine quaternion-order fact (composition of ideal classes), present in no
corpus and not in Mathlib.  They are named here so that a later inhabitant of
`RHClose.HeckeLOperator.HeckeTower` can cite them; none is assumed anywhere above. -/

/-- The unit-group divisibility: `2·w_j` divides the shell count.  This is what would let
`brandtShellMatrix` be valued in `ℤ` rather than `ℚ`. -/
def ShellDivisibility : Prop :=
  ∀ (n : ℕ) (i j : ClassIndex),
    (2 * ClassicalRH.BrandtData.eichlerWeights j) ∣ (shellCard n i j : ℤ)

/-- Hecke multiplicativity on coprime indices. -/
def ShellMultiplicative : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n →
    brandtShellMatrix m * brandtShellMatrix n = brandtShellMatrix (m * n)

/-- The prime-power recursion (the Ihara pencil) at good primes. -/
def ShellRecursion : Prop :=
  ∀ (p k : ℕ), Nat.Prime p → ¬ p ∣ 167 →
    brandtShellMatrix (p ^ (k + 2)) =
      brandtShellMatrix p * brandtShellMatrix (p ^ (k + 1)) - (p : ℚ) • brandtShellMatrix (p ^ k)

/-- Commutation of the shell matrices. -/
def ShellCommute : Prop :=
  ∀ m n : ℕ, brandtShellMatrix m * brandtShellMatrix n = brandtShellMatrix n * brandtShellMatrix m

/-- The Ward identity at good primes: the all-ones vector is a `(p+1)`-eigenvector. -/
def ShellWardPrime : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ p ∣ 167 →
    brandtShellMatrix p *ᵥ (fun _ => (1 : ℚ)) = ((p : ℚ) + 1) • (fun _ => (1 : ℚ))

end RHClose.BrandtShellMatrix

#print axioms RHClose.BrandtShellMatrix.shellBound_cutoff
#print axioms RHClose.BrandtShellMatrix.shellCard
#print axioms RHClose.BrandtShellMatrix.mem_shell_iff
#print axioms RHClose.BrandtShellMatrix.brandtShellMatrix
#print axioms RHClose.BrandtShellMatrix.brandtShellMatrix_nonneg
#print axioms RHClose.BrandtShellMatrix.shell_two_eq_homShell
#print axioms RHClose.BrandtShellMatrix.brandtShellMatrix_two_eq_B167
#print axioms RHClose.BrandtShellMatrix.brandtShellMatrix_one
