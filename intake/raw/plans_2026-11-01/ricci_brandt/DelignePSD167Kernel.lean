import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Plans.Nov01.RicciBrandt.DelignePSD167

/-!
# `DelignePSD167Kernel` — kernel upgrade of the two `native-decide` facts in `DelignePSD167`

Ledger 2026-07-10 "continued 13" (the ax-iom-closing campaign): `DelignePSD167.lean`
proves `deligne_psd_167` and `resolvent_pd_167` from exactly two facts checked by
`native-decide` over `ℚ` — `ldl_reconstructs` (the LDLᵀ reconstruction) and
`Dvec167_nonneg` (pivot nonnegativity). `native-decide` trusts the Lean *compiler*
(it evaluates the decision procedure via compiled native code and only checks the
`Bool = true` witness in the kernel), not just the kernel; that is compiler-trust
debt on an otherwise kernel-checked chain.

This file re-proves the same two `ℚ` facts (byte-identical statements, on
`DelignePSD167`'s own `Lmat167`/`Dvec167`/`M167Q` — nothing here is redefined)
using ordinary tactics (`norm_num`, `simp`, `fin_cases`) that produce kernel
proof terms, then re-runs `DelignePSD167`'s downstream ℝ-cast composition
(`ldl_reconstructs_R`, `Dvec167R_nonneg`, `deligne_psd_167`, `resolvent_pd_167`)
verbatim on the kernel facts. **No `native-decide`, no new axioms, anywhere in
this file.**

Hard lesson (this project, 2026-07-08, `BrandtData.lean`'s wave-5 triage, and
re-confirmed 2026-07-10): kernel `decide` on `ℚ` goals FAILS — `Rat`'s
normalization / division does not kernel-reduce (well-founded recursion in the
`Rat` numerals). `decide`/`decide +kernel` are not attempted below for that
reason. `norm_num` is the road: it produces certificate proof terms via ring
lemmas rather than by kernel-reducing `Rat` arithmetic directly.

Additive companion: `DelignePSD167.lean` is untouched; both files stand.

Success criterion: pure trio (`propext`, `Classical.choice`, `Quot.sound`) on
all five theorems below, verified by `#print axioms` in a standalone probe.

Background lane: no root-socket claim.
-/

namespace ClassicalRH.DelignePSD167Kernel

open Matrix

/-! ## §1. The two `native-decide` facts, kernel-checked -/

/-- All fourteen nonzero pivots are positive; the fifteenth is exactly zero
    (kernel dimension 1, the Eisenstein/photon mode). Kernel-checked (no
    `native-decide`): each of the 15 goals is a single literal rational-number
    sign check, closed by `norm_num` after unfolding the `![...]` literal. -/
theorem Dvec167_nonneg_kernel : ∀ i : Fin 15, 0 ≤ ClassicalRH.DelignePSD167.Dvec167 i := by
  intro i
  fin_cases i <;> norm_num [ClassicalRH.DelignePSD167.Dvec167]

set_option maxHeartbeats 1600000 in
/-- **LDLᵀ reconstruction**, kernel-checked (no `native-decide`): exact rational
    arithmetic, no charpoly, no eigenvalues. -/
theorem ldl_reconstructs_kernel :
    ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 *
        ClassicalRH.DelignePSD167.Lmat167ᵀ = ClassicalRH.DelignePSD167.M167Q := by
  -- Collapse `L * diagonal D` entrywise via `Matrix.mul_diagonal` (avoids a
  -- redundant nested Finset.sum expansion on the left factor).
  have hLD : ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 =
      Matrix.of (fun i j => ClassicalRH.DelignePSD167.Lmat167 i j * ClassicalRH.DelignePSD167.Dvec167 j) := by
    ext i j
    exact Matrix.mul_diagonal _ _ i j
  -- `D167` cast to `ℚ` is still the diagonal of the cast weights (same lemma,
  -- same proof, as `DelignePSD167.D167R_posDef`'s `hdiag`, but over `ℚ`).
  have hdiagQ : (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) =
      Matrix.diagonal (fun i => (ClassicalRH.BrandtData.eichlerWeights i : ℚ)) := by
    show (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) = _
    unfold ClassicalRH.BrandtData.D167
    exact Matrix.diagonal_map (by norm_num)
  -- Same `mul_diagonal` collapse for the right-hand side's `B167 · D167` term,
  -- stated directly against the (already-substituted) `diagonal` form so it
  -- composes with `hdiagQ` without a rewrite-order conflict.
  have hBD : ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ) *
      Matrix.diagonal (fun i => (ClassicalRH.BrandtData.eichlerWeights i : ℚ)) =
      Matrix.of (fun i j => (ClassicalRH.BrandtData.B167 i j : ℚ) *
        (ClassicalRH.BrandtData.eichlerWeights j : ℚ)) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply]
  have hLHS : ∀ i j : Fin 15,
      (ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 *
          ClassicalRH.DelignePSD167.Lmat167ᵀ) i j =
      ∑ k : Fin 15, ClassicalRH.DelignePSD167.Lmat167 i k * ClassicalRH.DelignePSD167.Dvec167 k *
        ClassicalRH.DelignePSD167.Lmat167 j k := by
    intro i j
    rw [hLD]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hRHS : ∀ i j : Fin 15, ClassicalRH.DelignePSD167.M167Q i j =
      3 * (if i = j then (ClassicalRH.BrandtData.eichlerWeights i : ℚ) else 0) -
        (ClassicalRH.BrandtData.B167 i j : ℚ) * (ClassicalRH.BrandtData.eichlerWeights j : ℚ) := by
    intro i j
    show ((3 : ℚ) • (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) -
        ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ) *
          ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) i j = _
    rw [Matrix.sub_apply, Matrix.smul_apply, hdiagQ, hBD]
    simp [Matrix.diagonal_apply, Matrix.of_apply]
  ext i j
  rw [hLHS, hRHS]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, ClassicalRH.DelignePSD167.Lmat167,
      ClassicalRH.DelignePSD167.Dvec167, ClassicalRH.BrandtData.B167,
      ClassicalRH.BrandtData.eichlerWeights] <;>
    norm_num

/-! ## §2. Re-running `DelignePSD167`'s ℝ-cast composition on the kernel facts

Everything below is `DelignePSD167`'s own downstream lemma composition
(`ldl_reconstructs_R`, `Dvec167R_nonneg`, `deligne_psd_167`, `resolvent_pd_167`),
copied verbatim with the two `native-decide` facts swapped for the kernel
facts proved in §1. No new mathematical content — this section exists only to
carry the kernel proof all the way to the same theorem statements
`DelignePSD167` exposes, so the kernel route is a drop-in replacement. -/

noncomputable section

theorem Dvec167R_nonneg_kernel : ∀ i : Fin 15, 0 ≤ ClassicalRH.DelignePSD167.Dvec167R i :=
  fun i => by
    show (0 : ℝ) ≤ (ClassicalRH.DelignePSD167.Dvec167 i : ℝ)
    exact_mod_cast Dvec167_nonneg_kernel i

/-- Casting the ℚ-level LDLᵀ identity up to ℝ via the ring hom `ℚ →+* ℝ`, exactly
    as `DelignePSD167.ldl_reconstructs_R`, but from the kernel-checked
    `ldl_reconstructs_kernel` instead of `native-decide`. -/
theorem ldl_reconstructs_R_kernel :
    ClassicalRH.DelignePSD167.Lmat167R * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167R *
        ClassicalRH.DelignePSD167.Lmat167Rᵀ = ClassicalRH.DelignePSD167.M167R := by
  have hcast : (ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 *
        ClassicalRH.DelignePSD167.Lmat167ᵀ).map (Rat.cast : ℚ → ℝ) =
      ClassicalRH.DelignePSD167.M167Q.map (Rat.cast : ℚ → ℝ) := by rw [ldl_reconstructs_kernel]
  have hLHS : (ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 *
        ClassicalRH.DelignePSD167.Lmat167ᵀ).map (Rat.cast : ℚ → ℝ) =
      ClassicalRH.DelignePSD167.Lmat167R * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167R *
        ClassicalRH.DelignePSD167.Lmat167Rᵀ := by
    ext i j
    simp [ClassicalRH.DelignePSD167.Lmat167R, ClassicalRH.DelignePSD167.Dvec167R, Matrix.mul_apply,
          Matrix.map_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hRHS : ClassicalRH.DelignePSD167.M167Q.map (Rat.cast : ℚ → ℝ) = ClassicalRH.DelignePSD167.M167R := by
    show ((3 : ℚ) • (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) -
        ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ) *
          ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)).map
        (Rat.cast : ℚ → ℝ) = ClassicalRH.DelignePSD167.M167R
    ext i j
    simp [ClassicalRH.DelignePSD167.M167R, ClassicalRH.DelignePSD167.B167R,
          ClassicalRH.DelignePSD167.D167R, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.map_apply]
  rw [← hLHS, hcast, hRHS]

/-- **Deligne/Ramanujan bound at level 167, kernel-checked end-to-end.**
    `DelignePSD167.deligne_psd_167`'s own proof, re-run on the kernel facts. -/
theorem deligne_psd_167_kernel : ClassicalRH.DelignePSD167.M167R.PosSemidef := by
  rw [← ldl_reconstructs_R_kernel]
  have hD : (Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167R).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Dvec167R_nonneg_kernel i)
  have h2 := hD.mul_mul_conjTranspose_same ClassicalRH.DelignePSD167.Lmat167R
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2

/-- **Resolvent PD at level 167, kernel-checked end-to-end.**
    `DelignePSD167.resolvent_pd_167`'s own proof, re-run on the kernel facts. -/
theorem resolvent_pd_167_kernel (β : ℝ) (hβ : 3 < β) :
    (β • ClassicalRH.DelignePSD167.D167R - ClassicalRH.DelignePSD167.B167R *
        ClassicalRH.DelignePSD167.D167R).PosDef := by
  have decomp : β • ClassicalRH.DelignePSD167.D167R - ClassicalRH.DelignePSD167.B167R *
      ClassicalRH.DelignePSD167.D167R =
      (β - 3) • ClassicalRH.DelignePSD167.D167R + ClassicalRH.DelignePSD167.M167R := by
    show β • ClassicalRH.DelignePSD167.D167R - ClassicalRH.DelignePSD167.B167R *
        ClassicalRH.DelignePSD167.D167R =
        (β - 3) • ClassicalRH.DelignePSD167.D167R +
          ((3 : ℝ) • ClassicalRH.DelignePSD167.D167R - ClassicalRH.DelignePSD167.B167R *
            ClassicalRH.DelignePSD167.D167R)
    rw [sub_smul]
    abel
  rw [decomp]
  exact (ClassicalRH.DelignePSD167.D167R_posDef.smul (by linarith : (0 : ℝ) < β - 3)).add_posSemidef
    deligne_psd_167_kernel

end

end ClassicalRH.DelignePSD167Kernel
