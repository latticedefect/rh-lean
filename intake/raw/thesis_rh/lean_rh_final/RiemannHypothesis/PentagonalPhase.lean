import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The pentagonal phase operator — the α-cluster spectral witness (probe)

The 12-dim pentagonal phase operator of thesis §3.7.3 written in the TREE's
real golden convention (`x² + x − 1`, roots `{1/φ, −φ}`, matching
`RiemannHypothesis.GoldenTermini` / `RiemannHypothesis.GoldenAlgebra`), NOT
the `x² − x − 1` convention.

`A` is the adjacency of the pentagon `C₅` (5-cycle on the icosahedral 5-cap,
vertices `0..4`), embedded in the 12-dim direction space `D₁₂` (`Z_A = 12`),
zero on the complementary 7 directions. Its spectrum is the pentagon spectrum
`2·cos(2πk/5)`:

* `2` (the closed/photon mode, `k=0`),
* `1/φ = 2cos72°` (×2),  `−φ = 2cos144°` (×2)  — the golden pair, the roots
  of orbit-a's `x² + x − 1`,
* `0` (×7) — the kernel, `7 = σ₄(orbit-a) = φ⁴ + φ⁻⁴` (see
  `RiemannHypothesis.GoldenAlgebra.phi_pow4_add_inv_pow4`), the α-cluster's
  frustration `b`.

So (informally) `charpoly A = X⁷·(X−2)·(X²+X−1)²`, `dim ker = 7`, `Z_A = 12`.

## Witness set (over-determined, all plain-`decide` integer identities)

The `GoldenTermini` pattern (integer-matrix `decide` certificates). `charpoly`
itself is NOT decidable here (`Matrix.det` over `Polynomial ℤ` is a sum over
`12! ≈ 4.8·10⁸` permutations and `Polynomial` is not kernel-reducible —
`decide` hits max recursion). Instead three plain-`decide` witnesses PIN the
same spectrum:

1. `annihilator` — `(A²+A−1)(A−2)·A = 0`: the minimal polynomial
   `x(x−2)(x²+x−1)` annihilates `A`, so `spec A ⊆ {0, 2, 1/φ, −φ}`.
2. `trace_A = 0` and `trace_A_sq = 10`: with `a+b+2c = 12` (`a,b,c` the
   multiplicities of `0`, `2`, and each golden root) and `x²+x−1` irreducible
   over `ℚ` (conjugate roots share `c`), the traces `2b−c=0`, `4b+3c=10`
   force `b=1, c=2, a=7` — uniquely the claimed spectrum.
3. `ker_high` — the seven standard-basis kernel vectors `e₅ … e₁₁`,
   independently confirming `dim ker = 7`.

The golden pair is the clock `x²+x−1` (the fractal-invariant residue,
`ClassicalRH.Confluence.StabilityPillars.fractal_invariance`); the kernel
`7` and the ambient `12 = Z_A` are the α-cluster's spine.
-/

namespace RiemannHypothesis.PentagonalPhase

open Matrix

/-- The pentagonal phase operator: adjacency of the pentagon `C₅` on the
5-cap (rows/cols `0..4`), embedded in the 12-dim direction space, zero on the
complementary `7` directions. Symmetric integer matrix; spectrum
`{2, 1/φ (×2), −φ (×2), 0 (×7)}`. -/
def A : Matrix (Fin 12) (Fin 12) ℤ :=
  !![
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `tr A = 0` (zero diagonal). -/
theorem trace_A : trace A = 0 := by decide

/-- `tr A² = 10` (twice the `5` edges of `C₅`; `= 2² + 2(1/φ)² + 2φ² = 10`). -/
theorem trace_A_sq : trace (A ^ 2) = 10 := by decide

/-- **Annihilator (minimal polynomial):** `(A² + A − 1)(A − 2)·A = 0`, i.e.
`x(x−2)(x²+x−1)` kills `A`, so `spec A ⊆ {0, 2, 1/φ, −φ}`. -/
theorem annihilator : (A ^ 2 + A - 1) * (A - 2) * A = 0 := by decide

/-- **Kernel (7 vectors):** each standard basis vector `eⱼ` for `j ≥ 5` lies
in `ker A` (rows/cols `5..11` are zero), so `dim ker A = 7`. -/
theorem ker_high : ∀ j : Fin 12, 5 ≤ (j : ℕ) → A *ᵥ Pi.single j (1 : ℤ) = 0 := by
  decide

end RiemannHypothesis.PentagonalPhase

-- Axiom-cleanliness check (probe only):
#print axioms RiemannHypothesis.PentagonalPhase.annihilator
#print axioms RiemannHypothesis.PentagonalPhase.trace_A
#print axioms RiemannHypothesis.PentagonalPhase.trace_A_sq
#print axioms RiemannHypothesis.PentagonalPhase.ker_high
