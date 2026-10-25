import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `FrickeWitness` — the 15 similitude certificates (receipt 134, kernel-checked)

Transcribed verbatim from `sage/_out/134_fricke_certificate_feed.json`
(2026-07-02; all matrices computed and cross-checked exactly in Sage —
receipt 134, 2/2). Per right-ideal class j of the maximal order at p = 167:
the even integral Gram `G j` (trace pairing / nrd), the rescaled dual
`D j = 167·(G j)⁻¹` (integrality = the level-167 property, certified here
by `G·D = D·G = 167·1`), and the similitude witness `U j` (SL(4,ℤ),
ternary entries) certified by `Uᵀ·D·U = G` and `det U = 1`. Together:
**every class is Fricke-self-similar** — the arithmetic half of the
level-167 functional equation as pure kernel integer arithmetic (the
analytic half is `QuaternaryTheta.thetaSeries4_transform_S`).
Statements fixed by the ledger (receipts 132–134); fillers may not alter
the matrix literals — tactic adjustments only, reported verbatim.
-/

namespace ClassicalRH.Confluence.FrickeWitness

open Matrix

/-- Class 0: Gram of the ideal norm form. -/
def G0 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 84, 0; 0, 1, 0, 84]
/-- Class 0: the rescaled dual `167·G⁻¹`. -/
def D0 : Matrix (Fin 4) (Fin 4) ℤ := !![84, 0, -1, 0; 0, 84, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
/-- Class 0: the similitude witness. -/
def U0 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- Class 1: Gram. -/
def G1 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 0, 1, 0; 0, 4, 0, 3; 1, 0, 42, 0; 0, 3, 0, 44]
/-- Class 1: rescaled dual. -/
def D1 : Matrix (Fin 4) (Fin 4) ℤ := !![42, 0, -1, 0; 0, 44, 0, -3; -1, 0, 4, 0; 0, -3, 0, 4]
/-- Class 1: witness. -/
def U1 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- Class 2: Gram. -/
def G2 : Matrix (Fin 4) (Fin 4) ℤ := !![8, 0, 5, 0; 0, 8, 0, 3; 5, 0, 24, 0; 0, 3, 0, 22]
/-- Class 2: rescaled dual. -/
def D2 : Matrix (Fin 4) (Fin 4) ℤ := !![24, 0, -5, 0; 0, 22, 0, -3; -5, 0, 8, 0; 0, -3, 0, 8]
/-- Class 2: witness. -/
def U2 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- Class 3: Gram. -/
def G3 : Matrix (Fin 4) (Fin 4) ℤ := !![8, 0, 5, 4; 0, 8, 4, 3; 5, 4, 26, 4; 4, 3, 4, 24]
/-- Class 3: rescaled dual. -/
def D3 : Matrix (Fin 4) (Fin 4) ℤ := !![26, 4, -5, -4; 4, 24, -4, -3; -5, -4, 8, 0; -4, -3, 0, 8]
/-- Class 3: witness. -/
def U3 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 1, 1; 1, 0, 1, 1]

/-- Class 4: Gram. -/
def G4 : Matrix (Fin 4) (Fin 4) ℤ := !![16, 0, 13, 4; 0, 16, 4, 3; 13, 4, 22, 4; 4, 3, 4, 12]
/-- Class 4: rescaled dual. -/
def D4 : Matrix (Fin 4) (Fin 4) ℤ := !![22, 4, -13, -4; 4, 12, -4, -3; -13, -4, 16, 0; -4, -3, 0, 16]
/-- Class 4: witness. -/
def U4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-- Class 5: Gram. -/
def G5 : Matrix (Fin 4) (Fin 4) ℤ := !![32, 0, 29, 4; 0, 32, 4, 3; 29, 4, 32, 4; 4, 3, 4, 6]
/-- Class 5: rescaled dual. -/
def D5 : Matrix (Fin 4) (Fin 4) ℤ := !![32, 4, -29, -4; 4, 6, -4, -3; -29, -4, 32, 0; -4, -3, 0, 32]
/-- Class 5: witness. -/
def U5 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 1; -1, 0, 0, 0; 0, 0, 0, 1; -1, 0, -1, 0]

/-- Class 6: Gram. -/
def G6 : Matrix (Fin 4) (Fin 4) ℤ := !![16, 0, 13, 12; 0, 16, 12, 3; 13, 12, 30, 12; 12, 3, 12, 20]
/-- Class 6: rescaled dual. -/
def D6 : Matrix (Fin 4) (Fin 4) ℤ := !![30, 12, -13, -12; 12, 20, -12, -3; -13, -12, 16, 0; -12, -3, 0, 16]
/-- Class 6: witness. -/
def U6 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-- Class 7: Gram. -/
def G7 : Matrix (Fin 4) (Fin 4) ℤ := !![32, 0, 29, 12; 0, 32, 12, 3; 29, 12, 36, 12; 12, 3, 12, 10]
/-- Class 7: rescaled dual. -/
def D7 : Matrix (Fin 4) (Fin 4) ℤ := !![36, 12, -29, -12; 12, 10, -12, -3; -29, -12, 32, 0; -12, -3, 0, 32]
/-- Class 7: witness. -/
def U7 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-- Class 8: Gram. -/
def G8 : Matrix (Fin 4) (Fin 4) ℤ := !![32, 0, 29, 20; 0, 32, 20, 3; 29, 20, 44, 20; 20, 3, 20, 18]
/-- Class 8: rescaled dual. -/
def D8 : Matrix (Fin 4) (Fin 4) ℤ := !![44, 20, -29, -20; 20, 18, -20, -3; -29, -20, 32, 0; -20, -3, 0, 32]
/-- Class 8: witness. -/
def U8 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-- Class 9: Gram. -/
def G9 : Matrix (Fin 4) (Fin 4) ℤ := !![16, 0, 5, 0; 0, 16, 0, 11; 5, 0, 12, 0; 0, 11, 0, 18]
/-- Class 9: rescaled dual. -/
def D9 : Matrix (Fin 4) (Fin 4) ℤ := !![12, 0, -5, 0; 0, 18, 0, -11; -5, 0, 16, 0; 0, -11, 0, 16]
/-- Class 9: witness. -/
def U9 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- Class 10: Gram. -/
def G10 : Matrix (Fin 4) (Fin 4) ℤ := !![32, 0, 5, 0; 0, 32, 0, 27; 5, 0, 6, 0; 0, 27, 0, 28]
/-- Class 10: rescaled dual. -/
def D10 : Matrix (Fin 4) (Fin 4) ℤ := !![6, 0, -5, 0; 0, 28, 0, -27; -5, 0, 32, 0; 0, -27, 0, 32]
/-- Class 10: witness. -/
def U10 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- Class 11: Gram. -/
def G11 : Matrix (Fin 4) (Fin 4) ℤ := !![16, 0, 5, 8; 0, 16, 8, 11; 5, 8, 16, 8; 8, 11, 8, 22]
/-- Class 11: rescaled dual. -/
def D11 : Matrix (Fin 4) (Fin 4) ℤ := !![16, 8, -5, -8; 8, 22, -8, -11; -5, -8, 16, 0; -8, -11, 0, 16]
/-- Class 11: witness. -/
def U11 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-- Class 12: Gram. -/
def G12 : Matrix (Fin 4) (Fin 4) ℤ := !![32, 0, 5, 16; 0, 32, 16, 27; 5, 16, 14, 16; 16, 27, 16, 36]
/-- Class 12: rescaled dual. -/
def D12 : Matrix (Fin 4) (Fin 4) ℤ := !![14, 16, -5, -16; 16, 36, -16, -27; -5, -16, 32, 0; -16, -27, 0, 32]
/-- Class 12: witness. -/
def U12 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-- Class 13: Gram. -/
def G13 : Matrix (Fin 4) (Fin 4) ℤ := !![64, 0, 29, 52; 0, 64, 52, 35; 29, 52, 58, 52; 52, 35, 52, 64]
/-- Class 13: rescaled dual. -/
def D13 : Matrix (Fin 4) (Fin 4) ℤ := !![58, 52, -29, -52; 52, 64, -52, -35; -29, -52, 64, 0; -52, -35, 0, 64]
/-- Class 13: witness. -/
def U13 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 1; -1, 0, -1, 0]

/-- Class 14: Gram. -/
def G14 : Matrix (Fin 4) (Fin 4) ℤ := !![64, 0, 37, 0; 0, 64, 0, 27; 37, 0, 24, 0; 0, 27, 0, 14]
/-- Class 14: rescaled dual. -/
def D14 : Matrix (Fin 4) (Fin 4) ℤ := !![24, 0, -37, 0; 0, 14, 0, -27; -37, 0, 64, 0; 0, -27, 0, 64]
/-- Class 14: witness. -/
def U14 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, -1; 1, 0, 1, 0]

/-! ## The certificates

Per class: `G·D = 167·1` (D IS the rescaled dual), `Uᵀ·D·U = G` (the
Fricke partner is the same form in a new frame), `det U = 1`
(orientation-preserving). Kernel integer arithmetic, no search. -/

theorem cert0 : G0 * D0 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U0.transpose * D0 * U0 = G0 ∧ U0.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert1 : G1 * D1 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U1.transpose * D1 * U1 = G1 ∧ U1.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert2 : G2 * D2 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U2.transpose * D2 * U2 = G2 ∧ U2.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert3 : G3 * D3 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U3.transpose * D3 * U3 = G3 ∧ U3.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert4 : G4 * D4 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U4.transpose * D4 * U4 = G4 ∧ U4.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert5 : G5 * D5 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U5.transpose * D5 * U5 = G5 ∧ U5.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert6 : G6 * D6 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U6.transpose * D6 * U6 = G6 ∧ U6.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert7 : G7 * D7 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U7.transpose * D7 * U7 = G7 ∧ U7.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert8 : G8 * D8 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U8.transpose * D8 * U8 = G8 ∧ U8.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert9 : G9 * D9 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U9.transpose * D9 * U9 = G9 ∧ U9.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert10 : G10 * D10 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U10.transpose * D10 * U10 = G10 ∧ U10.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert11 : G11 * D11 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U11.transpose * D11 * U11 = G11 ∧ U11.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert12 : G12 * D12 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U12.transpose * D12 * U12 = G12 ∧ U12.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert13 : G13 * D13 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U13.transpose * D13 * U13 = G13 ∧ U13.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert14 : G14 * D14 = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U14.transpose * D14 * U14 = G14 ∧ U14.det = 1 := by
  refine ⟨by decide, by decide, by decide⟩

end ClassicalRH.Confluence.FrickeWitness
