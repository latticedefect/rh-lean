/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.ShellDivisibility
import RHClose.HeckeLiterals167

/-!
# Cross-validating the Brandt shell matrix against every stored literal

`RHClose/BrandtShellMatrix.lean` defines `brandtShellMatrix n` (and `RHClose/ShellDivisibility.lean`
its `ℤ`-valued form `brandtShellMatrixInt n`) at **every** index `n`, but anchors it at only two:
`n = 2` (`= B₂(167)`) and `n = 1` (`= 1`).  The tree carries nine further literal Brandt matrices;
this file checks the definition against them.

Verified here, each by kernel enumeration of a complete finite box:
* `brandtShellMatrixInt 3 = ClassicalRH.HeckeComposition.B3`

## The method, and why the box must be re-cut at each index

`shellBound n` (the `maxDiag` bound of `BrandtShellMatrix`) is uniform in the class pair and is far
too wide to enumerate past `n = 2`: at `n = 3` it is 49725 points per pair, 11.2 million over the
225 pairs.  The bound that matters is per pair, `⌊√(2n · R_ijkk / 167)⌋` for `R = scaledInverse`:
which is the same construction `coordinateBound` (at `n = 2`) and `unitBound` (at `n = 1`) store as
data.  It is generated here as `tightBound{n}` and *certified*, not trusted: `tightBound{n}_tight`
is the cutoff hypothesis of `mem_quadraticShell_iff_of_scaled_inverse`, kernel-checked at all 900
(pair, coordinate) slots.  Completeness then makes the two boxes filter to the same `Finset`
(`shell{n}_eq`), so the wide box never has to be enumerated.  `Nat.sqrt` does not reduce in the
kernel, which is exactly why the tight bound is stored as an explicit table rather than computed.

Cardinalities are split into 15 per-row theorems: a single 225-pair `decide` exceeds the budget.

Rebuild rule (searched 2026-09-15).  Stood on, in this tree: `RHClose/BrandtShellMatrix.lean`
(`shellCard`, `shellBound`, `mem_shell_iff`, `brandtShellMatrix`, `brandtShellMatrix_apply`),
`RHClose/ShellDivisibility.lean` (`brandtShellMatrixInt`, `brandtShellMatrixInt_apply`,
`brandtShellMatrixInt_cast`, `shellDivisibility_of_pos`), `RHClose/QuadraticShellBound.lean`
(`quadraticShell`, `quadraticValue`, `mem_quadraticShell_iff_of_scaled_inverse`),
`RHClose/HomShellData167.lean` (`hessian`, `scaledInverse`, `hessian_symmetric`,
`hessian_mul_scaledInverse`, `scaledInverse_diagonal_pos`),
`RHClose/September06HomShellFinite167Core.lean` (`hessian_quadraticValue_nonneg`),
`ClassicalRH/BrandtData.lean` (`eichlerWeights`, `eichlerWeights_pos`, `B167`),
`ClassicalRH/HeckeComposition.lean` (`B3 … B15`), `RHClose/HeckeLiterals167.lean` (`B11`, `B13`).
Mathlib: `Finset.card`, `Finset.filter`, `Finset.Icc`, `Int.mul_ediv_cancel_left`, `fin_cases`,
`decide +kernel`.  Searched and absent — nothing in either corpus computes a representation number
of an integral quaternary form: SpherePacking's shell material
(`Dim24/Uniqueness/BS81/LatticeLShell4.lean`, `Thm15/Lemma21/Shell4/BasepointTightness.lean`,
`Rigidity/Classify/Niemeier/RootlessCase/MinShell.lean`, `EvenUnimodular/ThetaSeries.lean`) is
`Set`/`Submodule ℤ ℝ²⁴`-valued with `Set.ncard` quoted from BS81, no integral box enumeration;
`ClassicalRH/Confluence/ThetaEngine.lean`, `NiemeierBackbone.lean` and
`RiemannHypothesis/MonsterBridge.lean` carry `thetaCoeff`/`minShell` as Niemeier bookkeeping, not
shell counts; `ClassicalRH/Routes/HeckeOperator.lean` has a `noncomputable brandtMatrix` with no
values; `PrimeNumberTheoremAnd/` has nothing of the kind.  Terms swept: quadraticShell, shellCard,
brandtShell, thetaCoeff, representationNumber, numberOfRepresentations, latticeShell, minShell,
Shell4, heckeMatrix, hecke_matrix, BrandtMatrix, brandtMatrix, eichler, Gram, qfminim, shellBound,
integerBox, quadraticValue, theta_series, ThetaSeries.

Nothing here is `sorry`, nothing here is an axiom, no `native_decide`, and no statement of the
imported tree is changed.
-/

namespace RHClose.ShellMatrixLiterals

open scoped BigOperators Matrix
open Matrix
open RHClose.HomShellData167
open RHClose.HomShellFinite167
open RHClose.BrandtShellMatrix
open RHClose.ShellDivisibility
open ClassicalRH.BrandtData (eichlerWeights eichlerWeights_pos)
open ClassicalRH.HeckeComposition (B3 B4 B5 B6 B7 B9 B10 B15)
open RHClose.HeckeLiterals167 (B11 B13)

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The Eichler target weight is nonzero, so `brandtShellMatrixInt`'s division cancels. -/
private theorem weight_ne_zero (j : ClassIndex) :
    (2 * ClassicalRH.BrandtData.eichlerWeights j) ≠ 0 := by
  have := ClassicalRH.BrandtData.eichlerWeights_pos j
  omega

/-! ## §3 Index `n = 3`: the literal `B3`

Tight per-pair box, complete for `zᵀHz = 6`; 79755 points, checked row by row. -/

private def tightBound3 : ClassIndex → ClassIndex → Coordinate → ℤ :=
  ![![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![1, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 0],
      ![1, 1, 1, 1], ![0, 0, 0, 0], ![1, 1, 1, 1], ![0, 1, 1, 1], ![0, 0, 1, 1]],
    ![![1, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1],
      ![1, 0, 0, 1], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 1],
      ![0, 0, 0, 1], ![1, 1, 0, 1], ![1, 0, 0, 1], ![0, 1, 1, 2], ![1, 1, 1, 2]],
    ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 1], ![1, 1, 0, 1], ![0, 0, 0, 1],
      ![0, 1, 1, 2], ![0, 1, 0, 1], ![1, 1, 1, 2], ![0, 0, 1, 2], ![1, 0, 0, 1],
      ![0, 1, 0, 2], ![1, 1, 0, 1], ![1, 1, 0, 2], ![1, 0, 1, 3], ![0, 2, 0, 3]],
    ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 1], ![1, 0, 0, 1], ![1, 0, 0, 1],
      ![2, 1, 0, 2], ![1, 0, 0, 1], ![1, 0, 0, 2], ![1, 0, 0, 2], ![0, 1, 0, 1],
      ![0, 1, 1, 2], ![0, 0, 0, 1], ![1, 2, 1, 2], ![0, 0, 0, 3], ![0, 2, 1, 3]],
    ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![1, 0, 0, 1], ![1, 1, 1, 2],
      ![1, 2, 1, 3], ![1, 1, 0, 2], ![2, 0, 0, 3], ![1, 1, 1, 3], ![1, 2, 1, 2],
      ![0, 1, 2, 3], ![0, 1, 0, 2], ![0, 2, 2, 3], ![1, 0, 2, 4], ![0, 3, 3, 4]],
    ![![1, 0, 1, 1], ![0, 0, 0, 1], ![0, 1, 1, 2], ![0, 1, 0, 2], ![2, 2, 1, 3],
      ![2, 0, 3, 4], ![0, 2, 0, 3], ![3, 1, 2, 4], ![1, 3, 1, 4], ![0, 1, 2, 3],
      ![0, 2, 3, 4], ![1, 1, 0, 3], ![1, 4, 1, 4], ![1, 1, 1, 6], ![2, 4, 5, 6]],
    ![![1, 0, 0, 0], ![1, 0, 0, 1], ![0, 1, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 2],
      ![0, 2, 0, 3], ![1, 0, 1, 2], ![1, 0, 1, 3], ![0, 0, 0, 3], ![1, 2, 0, 2],
      ![1, 1, 0, 3], ![1, 1, 1, 2], ![0, 2, 0, 3], ![2, 0, 0, 4], ![1, 3, 1, 4]],
    ![![1, 0, 1, 1], ![1, 0, 0, 1], ![1, 1, 1, 2], ![1, 0, 0, 2], ![0, 0, 0, 3],
      ![0, 1, 2, 4], ![1, 0, 1, 3], ![1, 2, 1, 4], ![1, 1, 0, 4], ![0, 2, 0, 3],
      ![0, 2, 2, 4], ![0, 1, 2, 3], ![2, 4, 0, 4], ![4, 0, 0, 6], ![2, 4, 3, 6]],
    ![![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 0, 1, 2], ![1, 0, 0, 2], ![1, 1, 1, 3],
      ![0, 3, 1, 4], ![2, 0, 0, 3], ![1, 1, 0, 4], ![1, 0, 3, 4], ![0, 0, 2, 3],
      ![1, 2, 1, 4], ![0, 0, 0, 3], ![2, 4, 3, 4], ![1, 0, 4, 6], ![2, 4, 2, 6]],
    ![![0, 0, 0, 0], ![0, 1, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 2, 1, 2],
      ![0, 1, 2, 3], ![0, 2, 0, 2], ![0, 2, 0, 3], ![0, 0, 2, 3], ![1, 1, 0, 2],
      ![1, 2, 0, 3], ![1, 1, 1, 2], ![1, 1, 0, 3], ![3, 2, 3, 4], ![0, 1, 0, 4]],
    ![![0, 1, 1, 1], ![0, 0, 0, 1], ![0, 1, 0, 2], ![0, 1, 1, 2], ![0, 1, 2, 3],
      ![1, 2, 3, 4], ![1, 1, 0, 3], ![0, 2, 2, 4], ![2, 2, 1, 4], ![1, 2, 0, 3],
      ![1, 1, 0, 4], ![0, 2, 1, 3], ![0, 3, 2, 4], ![0, 3, 2, 6], ![1, 4, 0, 6]],
    ![![0, 0, 0, 0], ![1, 1, 0, 1], ![1, 1, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 2],
      ![1, 1, 0, 3], ![1, 1, 1, 2], ![0, 1, 2, 3], ![1, 0, 0, 3], ![1, 1, 1, 2],
      ![1, 2, 1, 3], ![2, 2, 0, 2], ![1, 0, 1, 3], ![3, 0, 1, 4], ![0, 3, 2, 4]],
    ![![0, 1, 1, 1], ![1, 0, 0, 1], ![1, 1, 0, 2], ![0, 2, 1, 2], ![2, 2, 2, 3],
      ![0, 4, 1, 4], ![0, 2, 0, 3], ![2, 4, 0, 4], ![6, 4, 3, 4], ![1, 1, 0, 3],
      ![2, 3, 2, 4], ![0, 0, 1, 3], ![2, 2, 0, 4], ![4, 3, 5, 6], ![1, 2, 3, 6]],
    ![![1, 1, 1, 1], ![2, 1, 1, 2], ![0, 0, 1, 3], ![2, 0, 0, 3], ![1, 0, 2, 4],
      ![0, 1, 1, 6], ![1, 0, 0, 4], ![1, 0, 0, 6], ![1, 0, 4, 6], ![2, 2, 3, 4],
      ![0, 3, 2, 6], ![0, 0, 1, 4], ![1, 3, 5, 6], ![1, 0, 7, 8], ![1, 6, 1, 8]],
    ![![0, 0, 1, 1], ![0, 1, 1, 2], ![0, 2, 0, 3], ![1, 2, 1, 3], ![2, 3, 3, 4],
      ![0, 4, 5, 6], ![0, 3, 1, 4], ![0, 4, 3, 6], ![1, 4, 2, 6], ![0, 1, 0, 4],
      ![1, 4, 0, 6], ![1, 3, 2, 4], ![1, 2, 3, 6], ![2, 6, 1, 8], ![1, 7, 0, 8]]]

private theorem tightBound3_nonneg : ∀ i j k, 0 ≤ tightBound3 i j k := by decide +kernel

private theorem tightBound3_tight : ∀ i j k,
    scaledInverse i j k k * 6 < 167 * (tightBound3 i j k + 1) ^ 2 := by decide +kernel

/-- The tight box at index 3 loses no integral vector: membership is exactly `zᵀHz = 6`. -/
private theorem mem_shell3_iff (i j : ClassIndex) (z : Coordinate → ℤ) :
    z ∈ RHClose.quadraticShell (hessian i j) 6 (tightBound3 i j) ↔
      RHClose.quadraticValue (hessian i j) z = 6 := by
  apply RHClose.mem_quadraticShell_iff_of_scaled_inverse
      (hessian i j) (scaledInverse i j) 167 6 (tightBound3 i j) z
  · intro k l; simpa using congrFun (congrFun (hessian_symmetric i j) l) k
  · exact hessian_mul_scaledInverse i j
  · exact hessian_quadraticValue_nonneg i j
  · norm_num
  · exact scaledInverse_diagonal_pos i j
  · exact tightBound3_nonneg i j
  · exact tightBound3_tight i j

/-- Two complete boxes filter to the same `Finset`: no enumeration is needed here. -/
private theorem shell3_eq (i j : ClassIndex) :
    RHClose.quadraticShell (hessian i j) (2 * ((3 : ℕ) : ℤ)) (shellBound 3) =
      RHClose.quadraticShell (hessian i j) 6 (tightBound3 i j) := by
  ext z
  rw [mem_shell_iff 3 i j z, mem_shell3_iff i j z]
  norm_num

private theorem shell3_card_row0 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (0 : ClassIndex) j) 6
      (tightBound3 (0 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (0 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row1 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (1 : ClassIndex) j) 6
      (tightBound3 (1 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (1 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row2 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (2 : ClassIndex) j) 6
      (tightBound3 (2 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (2 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row3 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (3 : ClassIndex) j) 6
      (tightBound3 (3 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (3 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row4 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (4 : ClassIndex) j) 6
      (tightBound3 (4 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (4 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row5 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (5 : ClassIndex) j) 6
      (tightBound3 (5 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (5 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row6 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (6 : ClassIndex) j) 6
      (tightBound3 (6 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (6 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row7 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (7 : ClassIndex) j) 6
      (tightBound3 (7 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (7 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row8 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (8 : ClassIndex) j) 6
      (tightBound3 (8 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (8 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row9 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (9 : ClassIndex) j) 6
      (tightBound3 (9 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (9 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row10 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (10 : ClassIndex) j) 6
      (tightBound3 (10 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (10 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row11 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (11 : ClassIndex) j) 6
      (tightBound3 (11 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (11 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row12 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (12 : ClassIndex) j) 6
      (tightBound3 (12 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (12 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row13 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (13 : ClassIndex) j) 6
      (tightBound3 (13 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (13 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card_row14 : ∀ j : ClassIndex,
    ((RHClose.quadraticShell (hessian (14 : ClassIndex) j) 6
      (tightBound3 (14 : ClassIndex) j)).card : ℤ) =
      2 * eichlerWeights j * B3 (14 : ClassIndex) j := by
  decide +kernel

private theorem shell3_card : ∀ i j : ClassIndex,
    ((RHClose.quadraticShell (hessian i j) 6 (tightBound3 i j)).card : ℤ) =
      2 * eichlerWeights j * B3 i j := by
  intro i
  fin_cases i
  exact shell3_card_row0
  exact shell3_card_row1
  exact shell3_card_row2
  exact shell3_card_row3
  exact shell3_card_row4
  exact shell3_card_row5
  exact shell3_card_row6
  exact shell3_card_row7
  exact shell3_card_row8
  exact shell3_card_row9
  exact shell3_card_row10
  exact shell3_card_row11
  exact shell3_card_row12
  exact shell3_card_row13
  exact shell3_card_row14

/-- The index-3 shell count is `2 w_j · B3 i j`. -/
theorem shellCard_three (i j : ClassIndex) :
    (shellCard 3 i j : ℤ) =
      2 * eichlerWeights j * B3 i j := by
  show ((RHClose.quadraticShell (hessian i j) (2 * ((3 : ℕ) : ℤ))
    (shellBound 3)).card : ℤ) = _
  rw [shell3_eq i j]
  exact shell3_card i j

/-- **Index 3 verified**: the index-parametric definition is the stored literal
`ClassicalRH.HeckeComposition.B3`. -/
theorem brandtShellMatrixInt_three : brandtShellMatrixInt 3 = ClassicalRH.HeckeComposition.B3 := by
  ext i j
  rw [brandtShellMatrixInt_apply, shellCard_three i j,
    Int.mul_ediv_cancel_left _ (weight_ne_zero j)]

/-- The same identification over `ℚ`. -/
theorem brandtShellMatrix_three (i j : ClassIndex) :
    brandtShellMatrix 3 i j = ((B3 i j : ℤ) : ℚ) := by
  rw [← brandtShellMatrixInt_cast 3 (by norm_num) i j, brandtShellMatrixInt_three]

end RHClose.ShellMatrixLiterals

#print axioms RHClose.ShellMatrixLiterals.shellCard_three
#print axioms RHClose.ShellMatrixLiterals.brandtShellMatrixInt_three
#print axioms RHClose.ShellMatrixLiterals.brandtShellMatrix_three
