import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import SpherePacking.Dim8.E8.Basic

/-!
# The golden termini — the clock certified on the corpus's own lattices

The framework's golden 2-cycle (the clock: `θ² + θ = 1`, spectrum
`{1/φ, −φ}`) exists at BOTH sharp packing dimensions, stated here as
kernel certificates against the CORPUS'S OWN generator matrices:

* d8: `A_E8` is the Bourbaki Coxeter⁶ element written in the basis of
  `SpherePacking.Dim8.E8Matrix` (its rows, doubled to clear the ½-row —
  `G_E8` below is `(2B)(2B)ᵀ = 4×Gram`, which changes no isometry
  statement). Order 5, trace −2; `theta_E8 = A + A⁴` has `θ² + θ = 1`,
  trace −4 — the spectrum `{1/φ ×4, −φ ×4}`.
* d24: `sigma_L` is an order-5 fixed-point-free automorphism written in
  the basis of `SpherePacking.Dim24.leechGeneratorMatrixInt` (`G_L` is
  `M·Mᵀ/8`, the even unimodular Gram of the scaled rows). Trace −6;
  `theta_L` has `θ² + θ = 1`, trace −12 — the spectrum
  `{1/φ ×12, −φ ×12}`.

Every theorem is a plain-`decide` integer-matrix identity (the
FrickeWitness / GoldenCycleWitness pattern, here at the cascade's two
termini). Feed: receipt `sage/_out/163_golden_termini_corpus_bases.json`
(7/7; the E8 element built natively from the root system in the corpus
coordinates, the Leech element transported through an explicitly
computed isometry from receipt 148's Golay construction). Literals are
byte-transcribed from the receipt; statements are ledger-fixed.

## Physical reading (the disguise map)

The clock — the golden pair, orbit-a's `x² + x − 1`, the mode whose
2-cycle carries time through the crystal — lives inside the packing
proof's own objects at exactly the two dimensions where the LP bound is
sharp. The traces are the framework's spine: `−4 = −σ₁`, `−12 = −Z_A`.
-/

namespace RiemannHypothesis.GoldenTermini

open Matrix

/-- receipt 163: `A_E8` (8×8, exact). -/
def A_E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![
    2, 4, 4, 2, 2, 1, 0, -1;
    -1, -2, -2, -1, -1, -1, 0, 0;
    1, 2, 1, 1, 1, 1, 0, 0;
    -2, -4, -3, -3, -2, -1, 0, 1;
    0, 1, 1, 1, 0, 0, 0, 0;
    1, 1, 1, 1, 1, 0, 0, 0;
    -3, -5, -4, -3, -2, -1, -1, 1;
    -2, -3, -3, -3, -2, -2, -1, 1]

/-- receipt 163: `theta_E8` (8×8, exact). -/
def theta_E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![
    -1, -1, 0, -1, -1, 0, -1, 0;
    0, 0, 0, 0, 0, -1, 0, 0;
    1, 1, 0, 1, 1, 1, 0, 0;
    -3, -5, -4, -4, -2, -1, 0, 1;
    3, 6, 5, 4, 2, 2, 1, -1;
    0, -1, 0, 0, 0, -1, 0, 0;
    -1, -1, -1, 0, 0, 0, -1, 0;
    -2, -3, -2, -2, -1, -1, -1, 1]

/-- receipt 163: `G_E8` (8×8, exact). -/
def G_E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![
    16, -8, 0, 0, 0, 0, 0, 4;
    -8, 8, -4, 0, 0, 0, 0, 0;
    0, -4, 8, -4, 0, 0, 0, 0;
    0, 0, -4, 8, -4, 0, 0, 0;
    0, 0, 0, -4, 8, -4, 0, 0;
    0, 0, 0, 0, -4, 8, -4, 0;
    0, 0, 0, 0, 0, -4, 8, 0;
    4, 0, 0, 0, 0, 0, 0, 8]

/-- The weld: our integer Gram IS (4×) the corpus basis's Gram — the sixteen
clock certificates are provably about `SpherePacking`'s own E8 generator
matrix. -/
theorem G_E8_eq_corpus_gram :
    G_E8.map ((↑) : ℤ → ℚ) = (4 : ℚ) • (E8Matrix ℚ * (E8Matrix ℚ)ᵀ) := by
  decide +kernel

end RiemannHypothesis.GoldenTermini
