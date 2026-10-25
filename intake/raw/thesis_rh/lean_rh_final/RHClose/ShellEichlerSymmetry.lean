/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.BrandtShellMatrix

/-!
# The Eichler symmetry of the Brandt shell matrix, at every index

`RHClose/BrandtShellMatrix.lean` builds `brandtShellMatrix n i j = shellCard n i j / (2 w_j)` at
every index `n` and proves the two anchors `n = 1` and `n = 2`.  Of the five laws named there as
open (`ShellDivisibility`, `ShellMultiplicative`, `ShellRecursion`, `ShellCommute`,
`ShellWardPrime`) none is the Eichler relation itself, the *symmetry* law

  `w_j · T_n i j = w_i · T_n j i`.

This file proves that law, at every index `n`, from the stored Gram data alone.

## The mechanism

The law is equivalent to symmetry of the raw counts, `shellCard n i j = shellCard n j i`.
Classically that is quaternion conjugation carrying `L_ij` to `L_ji`; conjugation preserves the
reduced norm, so it permutes each norm shell.  What the *stored* data supports is the same
statement one step down: for every pair the Gram matrices `hessian i j` and `hessian j i` are
ℤ-congruent — there is a unimodular `U` with `Uᵀ * (hessian i j) * U = hessian j i` — and then
`z ↦ U *ᵥ z` is the shell bijection.  `quadraticValue_mulVec` is the transport
(`quadraticValue H (U *ᵥ z) = quadraticValue (Uᵀ * H * U) z`; generic, no data), `shellConj` is the
table of the 225 conjugators, and completeness (`mem_shell_iff`) carries membership at both ends.
So the bijection is one `Finset.card_nbij'` with **no enumeration of shells at all**, and the
proof is uniform in `n`: the index enters only through the target `2 * n`.

## The conjugator is not uniform in the pair

A single fixed `U` does not exist, and that is a computed obstruction, not an exhausted search.
Any fixed `U` would in particular satisfy `Uᵀ * (hessian 0 0) * U = hessian 0 0`, i.e. lie in
`Aut(hessian 0 0)`, a group of order 32 — computed twice, by PARI `qfauto` closure and by an
independent brute force over the certified coordinate box, agreeing at 32.  None of those 32
satisfies the congruence at the pair `(0, 3)`.  The natural guess, quaternion conjugation
`(re, i, j, k) ↦ (re, -i, -j, -k)` — which does preserve the diagonal ambient norm of
`HomShellArithmetic167.reducedNorm_eq_coordinates` — fails too: an exhaustive sweep of all 384
signed permutations of the four coordinates leaves none valid across the 225 pairs.  The reason is
structural: the stored bases `homBasis i j` are reduced pair by pair, so a conjugator is pinned
only up to `Aut`, and the 225 local choices cannot be aligned.  Hence `shellConj` is genuine
per-pair data — 225 matrices with entries in `{-1, 0, 1}`.  Its provenance (PARI `qfisom`, the
minimal representative of the `Aut`-coset, with `shellConj j i` taken to be `(shellConj i j)⁻¹`
and `shellConj i i = 1`) is *not* trusted by the proof: both defining properties are kernel-checked
below by `shellConj_congr` and `shellConj_mul`.

## What is proved

* `quadraticValue_mulVec` — congruence transport for integral quadratic values (generic).
* `shellConj_congr` — the 225 ℤ-congruences, kernel-checked (15 private rows).
* `shellConj_mul` — `shellConj i j * shellConj j i = 1`, so every conjugator is unimodular.
* `shellCard_symm` — `shellCard n i j = shellCard n j i` for **every** `n`.
* `eichlerWeights_mul_brandtShellMatrix` — `w_j · T_n i j = w_i · T_n j i` for every `n`.
* `brandtShellMatrix_mul_weightDiag` — the same law in the tree's matrix shape `T_n * D = D * T_nᵀ`,
  the index-`n` form of `ClassicalRH.BrandtData.B167_eichler_relation`.
* `eichlerWeights_mul_B167` — at `n = 2` this recovers the stored literal's relation over ℚ.

The law is *not* symmetry of `brandtShellMatrix`: `B167` is not symmetric, and the weights
`w = (2,1,1,1,1,1,1,1,1,1,1,3,1,1,1)` are exactly the defect.  Nothing here is `sorry`, nothing
here is an axiom, and no statement of the imported tree is changed.

Numerically the symmetry was already visible in Sage: `16_riemann_hypothesis/sage/_out/
68_brandt_theta_degree_form.json` records `sym_err = 4.44e-16` and `theta_match_over_225_div_2wj`
= 225/225 at every degree `2, 3, 5, 7, 11, 13` (against 221, 219, 217, 215, 209, 209 for the `w_i`
normalization — which is why `2 w_j`, not `2 w_i`, is the divisor in `brandtShellMatrix`).

Rebuild rule (searched 2026-09-15).  Stood on, in this tree: `RHClose/BrandtShellMatrix.lean`
(`shellCard`, `shellBound`, `mem_shell_iff`, `brandtShellMatrix`, `brandtShellMatrix_apply`,
`brandtShellMatrix_two_eq_B167`), `RHClose/QuadraticShellBound.lean` (`quadraticValue`,
`quadraticShell`), `RHClose/HomShellData167.lean` (`hessian`, `ClassIndex`, `Coordinate`),
`RHClose/HomShellArithmetic167.lean` (`reducedNorm_eq_coordinates`, which is what makes the
sign-flip candidate natural), `ClassicalRH/BrandtData.lean` (`eichlerWeights`, `eichlerWeights_pos`,
`B167`, `D167`, `B167_eichler_relation`).  Mathlib: `Finset.card_nbij'`, `Matrix.mulVec_mulVec`,
`Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`, `dotProduct_comm`, `Matrix.one_mulVec`,
`Matrix.mul_diagonal`, `Matrix.diagonal_mul`.  Searched and absent — no congruence/ℤ-equivalence
transport for integral quadratic forms and no shell-count symmetry to reuse: SpherePacking's shell
material (`Dim24/Uniqueness/BS81/LatticeLShell4.lean`, `Thm15/Lemma21/Shell4/*`,
`Thm15/Lemma16/Counts.lean`) is `Set`/`Submodule ℤ ℝ²⁴`-valued with no integral Gram congruence;
`ClassicalRH/Confluence/{ThetaEngine,QuaternaryTheta,NiemeierBackbone}.lean` and
`ClassicalRH/LeechThetaE4Cubed.lean` carry `unimodular` only as a lattice-level determinant
hypothesis, never as a change of coordinates between two Gram matrices; `RiemannHypothesis/` and
`PrimeNumberTheoremAnd/` carry neither.  Terms swept: card_bij, card_nbij, shellCard, eichler,
Eichler, unimodular, Unimodular, congruen, quadraticValue, conjugat, Gram, theta, Theta,
representationNumber, latticeShell.
-/

namespace RHClose.ShellEichlerSymmetry

open scoped BigOperators Matrix
open Matrix
open RHClose.HomShellData167
open RHClose.BrandtShellMatrix

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## §1 Congruence transport, with no data

Two lemmas about arbitrary integral matrices.  `quadraticValue_mulVec` is the whole geometric
content of this file: a linear change of coordinates transports the quadratic value along the
congruence `H ↦ Uᵀ H U`. -/

/-- The integral quadratic value is the obvious dot product. -/
theorem quadraticValue_eq_dotProduct {ι : Type*} [Fintype ι] (H : Matrix ι ι ℤ) (z : ι → ℤ) :
    RHClose.quadraticValue H z = z ⬝ᵥ (H *ᵥ z) := by
  simp only [RHClose.quadraticValue, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Congruence transport.**  Changing coordinates by `U` replaces the form by `Uᵀ H U`. -/
theorem quadraticValue_mulVec {ι : Type*} [Fintype ι] (H U : Matrix ι ι ℤ) (z : ι → ℤ) :
    RHClose.quadraticValue H (U *ᵥ z) = RHClose.quadraticValue (Uᵀ * H * U) z := by
  rw [quadraticValue_eq_dotProduct, quadraticValue_eq_dotProduct, ← Matrix.mulVec_mulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    dotProduct_comm]

/-! ## §2 The 225 conjugators

Row `i` of the table, as 15 matrices over the coordinates `(1, i, j, k)`.  Entries lie in
`{-1, 0, 1}`; the diagonal entries are the identity. -/

private def conjRow0 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]]

private def conjRow1 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]]

private def conjRow2 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]]

private def conjRow3 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]]]

private def conjRow4 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def conjRow5 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def conjRow6 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def conjRow7 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def conjRow8 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def conjRow9 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]]

private def conjRow10 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]]

private def conjRow11 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]]]

private def conjRow12 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]]]

private def conjRow13 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def conjRow14 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![-1, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]
/-- **The conjugator table.**  `shellConj i j` is a ℤ-unimodular change of coordinates carrying the
`(i, j)` Gram form to the `(j, i)` Gram form; both defining properties are kernel-checked below. -/
def shellConj : ClassIndex → ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![conjRow0, conjRow1, conjRow2, conjRow3, conjRow4, conjRow5, conjRow6, conjRow7, conjRow8,
    conjRow9, conjRow10, conjRow11, conjRow12, conjRow13, conjRow14]

/-! ### The 30 kernel-checked rows

Split by row, following the corpus pattern of `BrandtShellMatrix.unitShell_card_row*`.  Nothing
here mentions a shell or a bound: these are pure 4×4 integer matrix identities, so `shellBound`
(whose `Nat.sqrt` does not kernel-reduce) cannot get in the way. -/

private theorem shellConj_congr_row0 : ∀ j : ClassIndex,
    (shellConj 0 j)ᵀ * hessian 0 j * shellConj 0 j = hessian j 0 := by decide

private theorem shellConj_congr_row1 : ∀ j : ClassIndex,
    (shellConj 1 j)ᵀ * hessian 1 j * shellConj 1 j = hessian j 1 := by decide

private theorem shellConj_congr_row2 : ∀ j : ClassIndex,
    (shellConj 2 j)ᵀ * hessian 2 j * shellConj 2 j = hessian j 2 := by decide

private theorem shellConj_congr_row3 : ∀ j : ClassIndex,
    (shellConj 3 j)ᵀ * hessian 3 j * shellConj 3 j = hessian j 3 := by decide

private theorem shellConj_congr_row4 : ∀ j : ClassIndex,
    (shellConj 4 j)ᵀ * hessian 4 j * shellConj 4 j = hessian j 4 := by decide

private theorem shellConj_congr_row5 : ∀ j : ClassIndex,
    (shellConj 5 j)ᵀ * hessian 5 j * shellConj 5 j = hessian j 5 := by decide

private theorem shellConj_congr_row6 : ∀ j : ClassIndex,
    (shellConj 6 j)ᵀ * hessian 6 j * shellConj 6 j = hessian j 6 := by decide

private theorem shellConj_congr_row7 : ∀ j : ClassIndex,
    (shellConj 7 j)ᵀ * hessian 7 j * shellConj 7 j = hessian j 7 := by decide

private theorem shellConj_congr_row8 : ∀ j : ClassIndex,
    (shellConj 8 j)ᵀ * hessian 8 j * shellConj 8 j = hessian j 8 := by decide

private theorem shellConj_congr_row9 : ∀ j : ClassIndex,
    (shellConj 9 j)ᵀ * hessian 9 j * shellConj 9 j = hessian j 9 := by decide

private theorem shellConj_congr_row10 : ∀ j : ClassIndex,
    (shellConj 10 j)ᵀ * hessian 10 j * shellConj 10 j = hessian j 10 := by decide

private theorem shellConj_congr_row11 : ∀ j : ClassIndex,
    (shellConj 11 j)ᵀ * hessian 11 j * shellConj 11 j = hessian j 11 := by decide

private theorem shellConj_congr_row12 : ∀ j : ClassIndex,
    (shellConj 12 j)ᵀ * hessian 12 j * shellConj 12 j = hessian j 12 := by decide

private theorem shellConj_congr_row13 : ∀ j : ClassIndex,
    (shellConj 13 j)ᵀ * hessian 13 j * shellConj 13 j = hessian j 13 := by decide

private theorem shellConj_congr_row14 : ∀ j : ClassIndex,
    (shellConj 14 j)ᵀ * hessian 14 j * shellConj 14 j = hessian j 14 := by decide

/-- **The 225 ℤ-congruences.**  `hessian i j` and `hessian j i` are equivalent integral quadratic
forms, uniformly over the class pairs. -/
theorem shellConj_congr : ∀ i j : ClassIndex,
    (shellConj i j)ᵀ * hessian i j * shellConj i j = hessian j i := by
  intro i
  fin_cases i
  exact shellConj_congr_row0
  exact shellConj_congr_row1
  exact shellConj_congr_row2
  exact shellConj_congr_row3
  exact shellConj_congr_row4
  exact shellConj_congr_row5
  exact shellConj_congr_row6
  exact shellConj_congr_row7
  exact shellConj_congr_row8
  exact shellConj_congr_row9
  exact shellConj_congr_row10
  exact shellConj_congr_row11
  exact shellConj_congr_row12
  exact shellConj_congr_row13
  exact shellConj_congr_row14

private theorem shellConj_mul_row0 : ∀ j : ClassIndex,
    shellConj 0 j * shellConj j 0 = 1 := by decide

private theorem shellConj_mul_row1 : ∀ j : ClassIndex,
    shellConj 1 j * shellConj j 1 = 1 := by decide

private theorem shellConj_mul_row2 : ∀ j : ClassIndex,
    shellConj 2 j * shellConj j 2 = 1 := by decide

private theorem shellConj_mul_row3 : ∀ j : ClassIndex,
    shellConj 3 j * shellConj j 3 = 1 := by decide

private theorem shellConj_mul_row4 : ∀ j : ClassIndex,
    shellConj 4 j * shellConj j 4 = 1 := by decide

private theorem shellConj_mul_row5 : ∀ j : ClassIndex,
    shellConj 5 j * shellConj j 5 = 1 := by decide

private theorem shellConj_mul_row6 : ∀ j : ClassIndex,
    shellConj 6 j * shellConj j 6 = 1 := by decide

private theorem shellConj_mul_row7 : ∀ j : ClassIndex,
    shellConj 7 j * shellConj j 7 = 1 := by decide

private theorem shellConj_mul_row8 : ∀ j : ClassIndex,
    shellConj 8 j * shellConj j 8 = 1 := by decide

private theorem shellConj_mul_row9 : ∀ j : ClassIndex,
    shellConj 9 j * shellConj j 9 = 1 := by decide

private theorem shellConj_mul_row10 : ∀ j : ClassIndex,
    shellConj 10 j * shellConj j 10 = 1 := by decide

private theorem shellConj_mul_row11 : ∀ j : ClassIndex,
    shellConj 11 j * shellConj j 11 = 1 := by decide

private theorem shellConj_mul_row12 : ∀ j : ClassIndex,
    shellConj 12 j * shellConj j 12 = 1 := by decide

private theorem shellConj_mul_row13 : ∀ j : ClassIndex,
    shellConj 13 j * shellConj j 13 = 1 := by decide

private theorem shellConj_mul_row14 : ∀ j : ClassIndex,
    shellConj 14 j * shellConj j 14 = 1 := by decide

/-- **Unimodularity, in the form actually used.**  `shellConj j i` is a two-sided inverse of
`shellConj i j`, so `z ↦ shellConj i j *ᵥ z` is a bijection of `Coordinate → ℤ`. -/
theorem shellConj_mul : ∀ i j : ClassIndex, shellConj i j * shellConj j i = 1 := by
  intro i
  fin_cases i
  exact shellConj_mul_row0
  exact shellConj_mul_row1
  exact shellConj_mul_row2
  exact shellConj_mul_row3
  exact shellConj_mul_row4
  exact shellConj_mul_row5
  exact shellConj_mul_row6
  exact shellConj_mul_row7
  exact shellConj_mul_row8
  exact shellConj_mul_row9
  exact shellConj_mul_row10
  exact shellConj_mul_row11
  exact shellConj_mul_row12
  exact shellConj_mul_row13
  exact shellConj_mul_row14

/-! ## §3 The shell bijection

The index `n` enters only as the target `2 * n`, so one bijection serves every index at once. -/

/-- Transport of the shell equation across the conjugator. -/
theorem quadraticValue_shellConj (i j : ClassIndex) (z : Coordinate → ℤ) :
    RHClose.quadraticValue (hessian j i) (shellConj j i *ᵥ z) =
      RHClose.quadraticValue (hessian i j) z := by
  rw [quadraticValue_mulVec, shellConj_congr j i]

/-- **The symmetry of the raw shell counts, at every index `n`.**  This is the Eichler relation
stripped of its weights. -/
theorem shellCard_symm (n : ℕ) (i j : ClassIndex) : shellCard n i j = shellCard n j i := by
  classical
  unfold shellCard
  refine Finset.card_nbij' (fun z => shellConj j i *ᵥ z) (fun w => shellConj i j *ᵥ w) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, mem_shell_iff] at hz ⊢
    rw [quadraticValue_shellConj i j z]
    exact hz
  · intro w hw
    simp only [Finset.mem_coe, mem_shell_iff] at hw ⊢
    rw [quadraticValue_shellConj j i w]
    exact hw
  · intro z _
    show shellConj i j *ᵥ (shellConj j i *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, shellConj_mul i j, Matrix.one_mulVec]
  · intro w _
    show shellConj j i *ᵥ (shellConj i j *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, shellConj_mul j i, Matrix.one_mulVec]

/-! ## §4 The Eichler relation -/

private theorem weight_mul_div (c w : ℚ) (hw : w ≠ 0) : w * (c / (2 * w)) = c / 2 := by
  field_simp

/-- **The Eichler relation at every index `n`:** `w_j · T_n i j = w_i · T_n j i`.

Both sides are `shellCard n i j / 2`; the weights are exactly what makes the asymmetric matrix
`brandtShellMatrix n` self-adjoint for the weighted inner product. -/
theorem eichlerWeights_mul_brandtShellMatrix (n : ℕ) (i j : ClassIndex) :
    (ClassicalRH.BrandtData.eichlerWeights j : ℚ) * brandtShellMatrix n i j =
      (ClassicalRH.BrandtData.eichlerWeights i : ℚ) * brandtShellMatrix n j i := by
  have hi : (0 : ℚ) < (ClassicalRH.BrandtData.eichlerWeights i : ℚ) := by
    exact_mod_cast ClassicalRH.BrandtData.eichlerWeights_pos i
  have hj : (0 : ℚ) < (ClassicalRH.BrandtData.eichlerWeights j : ℚ) := by
    exact_mod_cast ClassicalRH.BrandtData.eichlerWeights_pos j
  rw [brandtShellMatrix_apply, brandtShellMatrix_apply, shellCard_symm n i j,
    weight_mul_div _ _ hj.ne', weight_mul_div _ _ hi.ne']

/-! ## §5 The matrix shape, and the `n = 2` cross-check -/

/-- `D = diag(w)` over `ℚ`, the index-`n` counterpart of `ClassicalRH.BrandtData.D167`. -/
def weightDiag : Matrix ClassIndex ClassIndex ℚ :=
  Matrix.diagonal fun i => (ClassicalRH.BrandtData.eichlerWeights i : ℚ)

/-- **The Eichler relation in the tree's own shape:** `T_n * D = D * T_nᵀ`, for every `n`.  At
`n = 2` this is `ClassicalRH.BrandtData.B167_eichler_relation` over `ℚ`. -/
theorem brandtShellMatrix_mul_weightDiag (n : ℕ) :
    brandtShellMatrix n * weightDiag = weightDiag * (brandtShellMatrix n)ᵀ := by
  ext i j
  simp only [weightDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [mul_comm (brandtShellMatrix n i j)]
  exact eichlerWeights_mul_brandtShellMatrix n i j

/-- Specialising to `n = 2` recovers the stored literal's Eichler relation entrywise over `ℚ`,
an independent check of the index-parametric law against `B167_eichler_relation`. -/
theorem eichlerWeights_mul_B167 (i j : ClassIndex) :
    (ClassicalRH.BrandtData.eichlerWeights j : ℚ) * (ClassicalRH.BrandtData.B167 i j : ℚ) =
      (ClassicalRH.BrandtData.eichlerWeights i : ℚ) * (ClassicalRH.BrandtData.B167 j i : ℚ) := by
  have h := eichlerWeights_mul_brandtShellMatrix 2 i j
  rwa [brandtShellMatrix_two_eq_B167, brandtShellMatrix_two_eq_B167] at h

end RHClose.ShellEichlerSymmetry

#print axioms RHClose.ShellEichlerSymmetry.quadraticValue_eq_dotProduct
#print axioms RHClose.ShellEichlerSymmetry.quadraticValue_mulVec
#print axioms RHClose.ShellEichlerSymmetry.shellConj
#print axioms RHClose.ShellEichlerSymmetry.shellConj_congr
#print axioms RHClose.ShellEichlerSymmetry.shellConj_mul
#print axioms RHClose.ShellEichlerSymmetry.quadraticValue_shellConj
#print axioms RHClose.ShellEichlerSymmetry.shellCard_symm
#print axioms RHClose.ShellEichlerSymmetry.eichlerWeights_mul_brandtShellMatrix
#print axioms RHClose.ShellEichlerSymmetry.weightDiag
#print axioms RHClose.ShellEichlerSymmetry.brandtShellMatrix_mul_weightDiag
#print axioms RHClose.ShellEichlerSymmetry.eichlerWeights_mul_B167
