import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import ClassicalRH.DelignePSD167
import ClassicalRH.Confluence.TowerSystem

/-!
# `RamanujanCertificate` — Deligne by certificate (the `TowerSystem` docstring's
registered extension)

`TowerSystem.lean` registers, as a later extension, "a per-level `ramanujan`
certificate field — Deligne defined by certificate (`we define Deligne with
this`)." This file supplies that certificate type and its one general theorem:
an LDLᵀ witness that `bound•D − B·D` is PSD, for an abstract `TowerSystem.BrandtSystem`,
transporting `DelignePSD167`'s level-167 argument verbatim over the abstraction.
The level-167 instance is then reassembled from `DelignePSD167`'s own literals
(`Lmat167`, `Dvec167`), giving `deligne_psd_167` a second, certificate-mediated
proof (`deligne_psd_167'`).

## Source pointers

- `ClassicalRH/DelignePSD167.lean` — the level-167 LDLᵀ argument this file
  abstracts (`ldl_reconstructs`, `ldl_reconstructs_R`, `deligne_psd_167`).
- `ClassicalRH/Confluence/TowerSystem.lean` — `BrandtSystem`, `B167System`.
-/

namespace ClassicalRH.Confluence.RamanujanCertificate

set_option linter.dupNamespace false

open Matrix

/-- An LDLᵀ Ramanujan certificate for a Brandt system at eigenvalue bound
`bound`: witnesses that `bound•D − B·D` (`D = diag w`) is PSD via an exact
rational LDLᵀ factorization — the per-level Deligne bound as checkable data. -/
structure RamanujanCertificate {n : ℕ} (S : TowerSystem.BrandtSystem n) (bound : ℚ) where
  /-- the LDLᵀ lower-triangular factor -/
  L : Matrix (Fin n) (Fin n) ℚ
  /-- the pivot vector -/
  Dv : Fin n → ℚ
  /-- the LDLᵀ identity: `L·diag(Dv)·Lᵀ = bound•diag(w) − B·diag(w)` -/
  reconstructs : L * Matrix.diagonal Dv * Lᵀ =
    bound • Matrix.diagonal (fun i => (S.w i : ℚ)) -
      (S.B.map (Int.cast : ℤ → ℚ)) * Matrix.diagonal (fun i => (S.w i : ℚ))
  /-- every pivot is nonnegative -/
  nonneg : ∀ i, 0 ≤ Dv i

/-- **Deligne by certificate.** A `RamanujanCertificate` at `bound` transports
directly to a `PosSemidef` statement over `ℝ` — the LDLᵀ⟹PSD argument of
`DelignePSD167.deligne_psd_167`, carried out once for any `BrandtSystem`. -/
theorem deligne_of_certificate {n : ℕ} {S : TowerSystem.BrandtSystem n} {bound : ℚ}
    (c : RamanujanCertificate S bound) :
    ((bound : ℝ) • Matrix.diagonal (fun i => (S.w i : ℝ)) -
      (S.B.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal (fun i => (S.w i : ℝ))).PosSemidef := by
  set LR : Matrix (Fin n) (Fin n) ℝ := c.L.map (Rat.cast : ℚ → ℝ) with hLR_def
  set DvR : Fin n → ℝ := fun i => (c.Dv i : ℝ) with hDvR_def
  have hDvR_nonneg : ∀ i, 0 ≤ DvR i := fun i => by
    show (0 : ℝ) ≤ (c.Dv i : ℝ)
    exact_mod_cast c.nonneg i
  have hrecon_R : LR * Matrix.diagonal DvR * LRᵀ =
      (bound : ℝ) • Matrix.diagonal (fun i => (S.w i : ℝ)) -
        (S.B.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal (fun i => (S.w i : ℝ)) := by
    have hcast : (c.L * Matrix.diagonal c.Dv * c.Lᵀ).map (Rat.cast : ℚ → ℝ) =
        (bound • Matrix.diagonal (fun i => (S.w i : ℚ)) -
          (S.B.map (Int.cast : ℤ → ℚ)) * Matrix.diagonal (fun i => (S.w i : ℚ))).map
          (Rat.cast : ℚ → ℝ) := by rw [c.reconstructs]
    have hLHS : (c.L * Matrix.diagonal c.Dv * c.Lᵀ).map (Rat.cast : ℚ → ℝ) =
        LR * Matrix.diagonal DvR * LRᵀ := by
      ext i j
      simp [hLR_def, hDvR_def, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply]
    have hRHS : (bound • Matrix.diagonal (fun i => (S.w i : ℚ)) -
          (S.B.map (Int.cast : ℤ → ℚ)) * Matrix.diagonal (fun i => (S.w i : ℚ))).map
          (Rat.cast : ℚ → ℝ) =
        (bound : ℝ) • Matrix.diagonal (fun i => (S.w i : ℝ)) -
          (S.B.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal (fun i => (S.w i : ℝ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_diagonal,
          Matrix.diagonal_apply, smul_eq_mul]
        push_cast; ring
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_diagonal,
          Matrix.diagonal_apply, if_neg h, smul_eq_mul, mul_zero]
        push_cast; ring
    rw [← hLHS, hcast, hRHS]
  rw [← hrecon_R]
  have hD : (Matrix.diagonal DvR).PosSemidef := Matrix.PosSemidef.diagonal hDvR_nonneg
  have h2 := hD.mul_mul_conjTranspose_same LR
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2

/-! ## §2. The level-167 instance -/

/-- **Level 167 — Deligne by certificate.** `DelignePSD167`'s own `Lmat167`,
`Dvec167` literals, reused directly as a `RamanujanCertificate` for
`TowerSystem.B167System` at `bound = 3`. -/
def B167Certificate : RamanujanCertificate TowerSystem.B167System 3 where
  L := ClassicalRH.DelignePSD167.Lmat167
  Dv := ClassicalRH.DelignePSD167.Dvec167
  reconstructs := by
    show ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 *
        ClassicalRH.DelignePSD167.Lmat167ᵀ =
      (3 : ℚ) • Matrix.diagonal (fun i => (TowerSystem.B167System.w i : ℚ)) -
        (TowerSystem.B167System.B.map (Int.cast : ℤ → ℚ)) *
          Matrix.diagonal (fun i => (TowerSystem.B167System.w i : ℚ))
    have hw : TowerSystem.B167System.w = ClassicalRH.BrandtData.eichlerWeights := by decide
    rw [hw]
    show ClassicalRH.DelignePSD167.Lmat167 * Matrix.diagonal ClassicalRH.DelignePSD167.Dvec167 *
        ClassicalRH.DelignePSD167.Lmat167ᵀ =
      (3 : ℚ) • Matrix.diagonal (fun i => (ClassicalRH.BrandtData.eichlerWeights i : ℚ)) -
        ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ) *
          Matrix.diagonal (fun i => (ClassicalRH.BrandtData.eichlerWeights i : ℚ))
    rw [← Matrix.diagonal_map (show (Int.cast : ℤ → ℚ) 0 = 0 by norm_num)]
    exact ClassicalRH.DelignePSD167.ldl_reconstructs
  nonneg := ClassicalRH.DelignePSD167.Dvec167_nonneg

/-- **Corollary**: the level-167 Deligne bound, reproved via the certificate
route (a second, independent derivation of `DelignePSD167.deligne_psd_167`,
now mediated by the abstract `deligne_of_certificate`). -/
theorem deligne_psd_167' :
    ((3 : ℝ) • Matrix.diagonal (fun i => (TowerSystem.B167System.w i : ℝ)) -
      (TowerSystem.B167System.B.map (Int.cast : ℤ → ℝ)) *
        Matrix.diagonal (fun i => (TowerSystem.B167System.w i : ℝ))).PosSemidef :=
  deligne_of_certificate B167Certificate

end ClassicalRH.Confluence.RamanujanCertificate
