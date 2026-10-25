import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import RiemannHypothesis.GoldenTermini
import SpherePacking.Dim24.LeechLattice.Defs

/-!
# The golden terminus, d24 — the clock on the corpus's Leech basis

The d24 half of `GoldenTermini` (see that module's docstring): `sigma_L`
is an order-5 fixed-point-free automorphism written in the basis of
`SpherePacking.Dim24.leechGeneratorMatrixInt` (`G_L = M·Mᵀ/8`), traces
−6 / −12, spectrum `{1/φ ×12, −φ ×12}`. Feed: receipt
`sage/_out/163_golden_termini_corpus_bases.json` (7/7). Statements are
ledger-fixed; the proofs are 24×24 kernel-`decide` identities whose raw
form OOMs the elaborator — the fills must go through a kernel-friendly
evaluation route (`Matrix.mulᵣ`/reflection or a ℤ-list bridge), NO
native_decide, no axioms. Un-wired until green.
-/

namespace RiemannHypothesis.GoldenTerminiLeech

open Matrix
open RiemannHypothesis.GoldenTermini

/-- receipt 163: `sigma_L` (24×24, exact). -/
def sigma_L : Matrix (Fin 24) (Fin 24) ℤ :=
  !![
    -4, 0, 1, 1, 1, 0, -1, 2, 2, 1, 1, 0, 2, -1, -1, 0, 0, -1, 0, 1, -2, 1, 0, 0;
    -1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 1, -1, 0, 0, -1, 0, 1, 1, -1, 1, 0, -1;
    2, -1, -1, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1;
    -1, 0, 0, 0, 0, 0, -1, 2, 1, 1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0;
    -4, 0, 1, 2, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0, -1, 1, -2, 1, 1, -1;
    -2, 0, 1, 1, 0, 0, -1, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, -1, 1, 0, -1;
    2, -1, -1, 0, -1, 0, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 0, -1;
    -2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 2, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    -1, 0, 1, 0, 0, -1, -1, 2, 1, 1, 1, -1, 1, -1, -1, 0, -1, -1, 1, 1, -1, 1, 0, 0;
    -7, 1, 3, 2, 1, 1, -1, 1, 2, 2, 2, -2, 1, -1, -1, 1, 0, -1, -1, 2, -2, 1, 1, -1;
    -1, 0, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1, 1, -1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0;
    -4, 0, 1, 1, 2, 1, 1, 0, 1, 0, 1, 1, 1, 0, -2, 0, 0, 0, -1, 0, -1, 0, 1, 0;
    -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, -1, -1, 0, -1, 0, 0, 0, -1, 1, 1, -1;
    -2, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0, -1, 1, -1, 0, -1, 1, 0, 0, 1, -1;
    -1, -1, -1, -1, 2, 0, 0, 2, 2, 0, 0, 2, 2, -1, -2, -1, 1, -1, -1, -1, 0, 0, 0, 1;
    2, -2, -1, -1, 0, -1, -1, 2, 1, 0, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 1;
    5, -2, -2, -2, -1, -1, -1, 2, 0, 0, -1, 1, 1, -1, 0, -1, -1, -1, 1, 0, 1, 0, -1, 1;
    -1, -1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 1, 0, -1, 2, 1, 1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, -1, 1, 0, -1;
    6, -2, -3, -2, -1, 0, 0, 0, -1, -1, -1, 2, 0, 0, 0, -1, -1, 1, 0, -1, 2, -1, -1, 1;
    6, -2, -2, -2, -1, -1, 0, 0, -1, -1, -1, 2, 0, 0, 0, -1, -1, 0, 1, -1, 2, -1, -1, 1;
    0, -1, 0, 0, 0, 1, 1, -1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 2, -1, 0, 0;
    3, -1, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, -1]

/-- receipt 163: `theta_L` (24×24, exact). -/
def theta_L : Matrix (Fin 24) (Fin 24) ℤ :=
  !![
    8, -3, -3, -2, -3, -2, -2, 2, 0, 1, -1, 0, 0, 0, 2, -1, -1, -1, 1, 0, 2, -1, -2, 2;
    3, -2, -2, -1, 0, -1, -2, 2, 1, 1, -1, 1, 1, -1, 1, -1, 0, -1, 0, 0, 0, 0, -1, 1;
    5, -2, -2, -1, -2, -1, -2, 2, 0, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1, 1, 0, 0, 0;
    3, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, -1, 1;
    3, -1, -1, -1, -2, -1, -1, 2, 0, 1, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    3, -2, -1, 0, -1, -2, -1, 2, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0;
    2, -1, -1, 0, -1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 1, -1, -1, 1;
    -1, -1, 0, 0, 1, 0, -1, 2, 1, 1, 0, 0, 1, -1, -1, 0, 0, -1, -1, 1, -1, 1, 1, -1;
    5, -1, -1, -1, -2, -1, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, -1, -1, 1;
    3, 0, -1, -1, -1, -1, -1, 1, 0, 1, 0, -1, 0, -1, 1, 0, -1, -1, 1, 0, 1, 0, -1, 1;
    3, -2, -1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1, -1, -1, 2;
    -1, 0, 0, 0, 1, 0, -1, 1, 2, 1, 1, -1, 1, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 1;
    4, -2, -2, -1, 0, -1, 0, 1, 0, -1, -1, 2, 0, 1, 0, -1, 0, 0, 0, -1, 0, -1, 0, 1;
    0, 0, 0, 0, 1, -1, -1, 2, 0, 0, -1, 1, 1, -1, 0, 0, 0, -1, 0, 0, -2, 1, 1, -1;
    1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, -1, 1, 0;
    -3, 0, 1, 0, 2, 0, 1, 1, 2, 0, 0, 1, 1, 0, -2, 0, 1, -1, -1, -1, -1, 0, 1, 0;
    8, -3, -3, -3, -2, -2, -1, 2, 0, 0, -1, 1, 0, 0, 1, -1, -1, -1, 1, -1, 2, -1, -2, 2;
    4, -1, -1, -2, -1, -1, -1, 2, 0, 1, -1, 0, 0, -1, 0, 0, -1, -2, 1, 0, 1, 0, 0, 0;
    2, -1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 1, 0, -1, 2, 2, 1, 0, 0, 1, -1, 0, 0, 1, -1, -1, -1, -1, 0, 0, 0;
    2, -1, -1, -1, 1, 0, 0, 1, 0, -1, -1, 2, 0, 0, -1, 0, 0, 0, -1, -1, -1, 0, 1, 0;
    5, -1, -1, -1, -1, -1, 0, 0, -2, -1, -1, 1, -1, 1, 0, 0, -1, 0, 1, -1, 1, -1, 0, 0;
    2, -1, 0, -1, 0, 0, 1, -1, -1, -1, 0, 1, 0, 1, -1, 0, -1, 1, 0, -1, 1, -1, 0, 0;
    -5, 1, 2, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, -2, 1, 0, 0, -1, 0, -1, 1, 2, -3]

/-- receipt 163: `G_L` (24×24, exact). -/
def G_L : Matrix (Fin 24) (Fin 24) ℤ :=
  !![
    8, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 2, 2, 2, 4, 2, 2, 2, 0, 0, 0, -3;
    4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 0, 0, -1;
    4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 0, 0, -1;
    4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 0, 0, -1;
    4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, -1;
    4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 0, 0, -1;
    4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 0, 0, 0, -1;
    2, 2, 2, 2, 2, 2, 2, 4, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 0, 0, 1;
    4, 2, 2, 2, 2, 2, 2, 1, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, -1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 0, 1, 0, -1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 4, 2, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 1, -1;
    2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 4, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1, 1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, -1;
    2, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 4, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1;
    2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 1, 2, 1;
    2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 4, 1, 2, 2, 2, 2, 1, 1, 1;
    4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 4, 2, 2, 2, 1, 1, 1, -1;
    2, 1, 2, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2, 1, 1;
    2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 1;
    2, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 1, 1, 1;
    0, 1, 1, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 2, 2, 2, 1, 2, 2, 2, 4, 2, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 4, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 4, 2;
    -3, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 2, 2, 2, 4]

/-! ## The d8 certificates -/

theorem theta_E8_eq : theta_E8 = A_E8 ^ 4 + A_E8 := by decide
theorem A_E8_order5 : A_E8 ^ 5 = 1 := by decide
theorem A_E8_ne_one : A_E8 ≠ 1 := by decide
theorem A_E8_isometry : A_E8 * G_E8 * A_E8ᵀ = G_E8 := by decide
theorem theta_E8_golden : theta_E8 ^ 2 + theta_E8 = 1 := by decide
theorem theta_E8_gram_symm : (theta_E8 * G_E8)ᵀ = theta_E8 * G_E8 := by decide
theorem A_E8_trace : A_E8.trace = -2 := by decide
theorem theta_E8_trace : theta_E8.trace = -4 := by decide

/-! ## The d24 certificates

24×24 kernel `decide`: recursion depth and heartbeats raised for this
section only (pure kernel reduction — no compiler trust; the
GoldenLeechWitness precedent). -/

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem theta_L_eq : theta_L = sigma_L ^ 4 + sigma_L := by decide +kernel
theorem sigma_L_order5 : sigma_L ^ 5 = 1 := by decide +kernel
theorem sigma_L_ne_one : sigma_L ≠ 1 := by decide +kernel
theorem sigma_L_isometry : sigma_L * G_L * sigma_Lᵀ = G_L := by decide +kernel
theorem theta_L_golden : theta_L ^ 2 + theta_L = 1 := by decide +kernel
theorem theta_L_gram_symm : (theta_L * G_L)ᵀ = theta_L * G_L := by decide +kernel
theorem sigma_L_trace : sigma_L.trace = -6 := by decide +kernel
theorem theta_L_trace : theta_L.trace = -12 := by decide +kernel

/-- The weld: 8× our Gram IS the corpus Leech generator matrix's Gram —
the d24 clock certificates are provably about `leechGeneratorMatrixInt`. -/
theorem G_L_eq_corpus_gram :
    (8 : ℤ) • G_L =
      SpherePacking.Dim24.leechGeneratorMatrixInt
        * SpherePacking.Dim24.leechGeneratorMatrixIntᵀ := by
  decide +kernel

end RiemannHypothesis.GoldenTerminiLeech
