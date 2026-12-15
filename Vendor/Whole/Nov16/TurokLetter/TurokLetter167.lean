-- MOVED from intake/raw/plans_2026-11-16/turok_letter/TurokLetter167.lean@b75b7a677 (whole file, raw).
/-
Lean tests of the finite level-167 claims of `8_letter_to_send.md` (Turok correspondence) against the sealed
`RH.Connect.BrandtGolden` data (`Definitions/Def_RH_Lattice_BrandtGolden.lean`). Intake only; not sealed.
Claims tested (ids from `claims_1.md`): 1.37 (inertia (8,7)), 1.46 (joint table with the Frobenius sheet parity),
1.34 (golden trace of H² is 27). The certificate matrices are produced by `inertia_cert.py` and checked here by the kernel.
-/
import Definitions.Def_RH_Lattice_BrandtGolden
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace RH.TurokLetter

open Matrix RH.Connect.BrandtGolden

/-- The mass-weighted Brandt form `y ↦ yᵀ diag(mass) B y` at level 167. -/
def massForm167 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.diagonal mass167 * brandt167

def certR : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1, -2, -2, 2, 2, 4, 0, 0, 0, 0, 0, 4, -8, 0, 0;
    0, 1, 1, -1, -1, -2, 0, 0, 0, 0, 0, -2, 4, 0, 0;
    0, 0, 2, -3, -3, 3, -1, 1, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 1, -7, 1, -1, 1, 0, 0, -4, 8, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, -2;
    0, 0, 0, 0, 4, -1, -1, 1, 3, -1, -1, 6, -6, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1;
    0, 0, 0, 1, 1, 2, 0, -1, -3, 0, 0, -4, 8, 0, 0;
    0, 0, 0, 0, 4, -1, 1, 0, 0, 0, 0, -2, 4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 6, -12, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 2, -4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 4, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, 0, 0]

def certS : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -1, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 18, 0, 0, 0, 0, 0, 36, 0, 12, 0, 0, 0;
    0, 0, 0, 9, -9, 0, -9, 0, 0, 27, -9, 9, -9, 0, 0;
    0, 0, 0, -1, 5, 2, 5, 0, 0, 1, 5, -1, 1, 0, 2;
    0, 0, 0, -4, -16, -1, -16, 0, 0, 4, 2, 2, 4, 0, -1;
    0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 18, 6, 0, 0, -9;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -27, 0, 0;
    0, 0, 0, 0, -36, 0, -36, 0, 0, 0, 0, 3, 9, 0, 0;
    0, 0, 0, 0, -12, 0, -12, 2, 2, 0, 0, 0, 0, 1, 12;
    0, 0, 0, 0, 12, 0, 12, 4, 4, 0, 0, 0, 0, -1, 6;
    0, 0, 0, 0, 6, 0, 6, 2, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -6, 0, -6, 1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 6, 0, -6, 2, -2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -6, 0, 6, 1, -1, 0, 0, 0, 0, 0, 0]

def certD : Fin 15 → ℤ := ![3, -12, 12, -24, 216, 108, -12, 24, -24, 18, -18, 108, -108, -36, 36]

def certC : Fin 15 → ℤ := ![1, 1, 2, 36, 36, 18, 36, 6, 6, 36, 36, 12, 36, 3, 18]

/-- `diag(mass) B` is symmetric (detailed balance, claim 1.28). -/
theorem massForm167_symm : massForm167ᵀ = massForm167 := by decide +kernel

/-- The certificate diagonalises the form. -/
theorem cert_diag : certRᵀ * massForm167 * certR = Matrix.diagonal certD := by decide +kernel

/-- The certificate is invertible over `ℚ`: `R * S` is diagonal with nonzero entries. -/
theorem cert_inv : certR * certS = Matrix.diagonal certC := by decide +kernel

theorem certC_ne_zero : ∀ i, certC i ≠ 0 := by decide

/-- The sheet parity of the certificate's columns: `+1` on columns `0 … 12`, `−1` on columns `13, 14`. -/
def sheetSign : Fin 15 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1]

/-- Columns `0 … 12` of the certificate are Frobenius-invariant and columns `13, 14` are Frobenius-odd (they span
the golden plane): permuting the rows by `frob167` multiplies each column by its sheet sign. -/
theorem cert_sheet : certR.submatrix (⇑frob167) id = certR * Matrix.diagonal sheetSign := by decide +kernel

/-- The sign pattern: 7 positive and 6 negative entries on the Frobenius-even columns, one of each on the
Frobenius-odd columns. -/
theorem cert_signs :
    (Finset.univ.filter (fun j : Fin 15 => j.val < 13 ∧ 0 < certD j)).card = 7 ∧
    (Finset.univ.filter (fun j : Fin 15 => j.val < 13 ∧ certD j < 0)).card = 6 ∧
    (Finset.univ.filter (fun j : Fin 15 => 13 ≤ j.val ∧ 0 < certD j)).card = 1 ∧
    (Finset.univ.filter (fun j : Fin 15 => 13 ≤ j.val ∧ certD j < 0)).card = 1 := by decide

/-- Inertia `(8, 7)` of the level-167 Brandt form with the joint table of the letter's claim 1.46: an invertible
change of basis diagonalises `diag(mass) B` with 8 positive and 7 negative entries, the Frobenius-even part
carrying `(7, 6)` and the Frobenius-odd (golden) plane `(1, 1)`. -/
theorem inertia_eight_seven :
    ∃ R S : Matrix (Fin 15) (Fin 15) ℤ, ∃ d c : Fin 15 → ℤ,
      (∀ i, c i ≠ 0) ∧ R * S = Matrix.diagonal c ∧ Rᵀ * massForm167 * R = Matrix.diagonal d ∧
      R.submatrix (⇑frob167) id = R * Matrix.diagonal sheetSign ∧
      (Finset.univ.filter (fun j : Fin 15 => j.val < 13 ∧ 0 < d j)).card = 7 ∧
      (Finset.univ.filter (fun j : Fin 15 => j.val < 13 ∧ d j < 0)).card = 6 ∧
      (Finset.univ.filter (fun j : Fin 15 => 13 ≤ j.val ∧ 0 < d j)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 15 => 13 ≤ j.val ∧ d j < 0)).card = 1 :=
  ⟨certR, certS, certD, certC, certC_ne_zero, cert_inv, cert_diag, cert_sheet, cert_signs⟩

/-- Claim 1.34: on the golden block `A = goldBlock` (the sealed `B` on `(gold1, gold2)`), `tr (3 − A)² = 27`. -/
theorem golden_trace_H_sq : ((3 • (1 : Matrix (Fin 2) (Fin 2) ℤ) - goldBlock) ^ 2).trace = 27 := by decide

end RH.TurokLetter
