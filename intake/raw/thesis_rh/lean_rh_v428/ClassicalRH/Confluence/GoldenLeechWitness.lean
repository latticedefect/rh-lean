import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# `GoldenLeechWitness` — the golden (Elser–Sloane) endomorphism on the Leech lattice (receipt 148)

Transcribed verbatim from `sage/_out/148_golden_leech_witness_feed.json`
(2026-07-03; all six checks C1–C6 pass in Sage, 6/6). `GL` is a
self-certified Gram matrix of the Leech lattice (det 1, min-norm 4,
kissing number 196560 — the Golay-code construction) and `sigma` is an
explicit order-5 fixed-point-free automorphism of the lattice preserving
`GL` (Nebe 2012 Proposition 2.4's witness). The golden endomorphism
`theta = sigma + sigma^4` satisfies Nebe's minimal polynomial
`X² + X − 1` — the framework's golden-block / orbit-a polynomial
(`x² + x − 1`, receipts 145/146) — as EXPLICIT INTEGER kernel
arithmetic: the Elser–Sloane projection ℝ²⁴ → ℝ⁴ is the eigenspace split
of `theta` at the two golden roots `{1/φ ×12, −φ ×12}` — the 24 = 12 + 12
golden split. `theta` is also self-adjoint for the Gram form
(`GL·theta = thetaᵀ·GL`). All four theorems below are `decide`
certificates on plain integer matrix arithmetic (no polynomial/charpoly
machinery — the charpoly certificate C6 of the receipt,
`(x²+x−1)^12`, is Sage-side only: Mathlib's `Matrix.det`/`charpoly` is
a sum over all `24! ≈ 6×10²³` permutations, combinatorially outside
`decide`'s reach at this size, so it is not attempted here). Statements
fixed by the ledger (receipt 148); fillers may not alter the literals —
tactic adjustments only, reported verbatim.
-/

namespace ClassicalRH.Confluence.GoldenLeechWitness

open Matrix

set_option maxRecDepth 8000

/-- The Leech lattice's Gram matrix (self-certified: det 1, min-norm 4,
kissing number 196560 — the Golay-code construction, receipt 148). -/
def GL : Matrix (Fin 24) (Fin 24) ℤ :=
  !![6, 2, 3, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5;
     2, 4, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0;
     3, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2;
     2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0;
     3, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 2, 1, 1, 2;
     3, 1, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2;
     3, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 2, 2;
     2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0;
     2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0;
     2, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0;
     3, 2, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 2;
     3, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 4, 1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2;
     3, 1, 2, 1, 2, 1, 1, 1, 0, 0, 2, 1, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4;
     3, 1, 2, 1, 2, 2, 1, 0, 1, 0, 1, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4;
     3, 1, 1, 0, 1, 2, 2, 1, 0, 1, 2, 1, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4;
     3, 1, 2, 0, 1, 1, 2, 1, 1, 0, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4;
     3, 1, 1, 0, 2, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 4;
     3, 0, 1, 1, 2, 2, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4;
     3, 0, 2, 1, 1, 2, 2, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4;
     3, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4;
     3, 0, 2, 0, 2, 2, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4;
     3, 0, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4;
     3, 1, 2, 1, 1, 1, 2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4;
     5, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8]

/-- An explicit order-5 fixed-point-free automorphism of the Leech
lattice preserving `GL` (Nebe 2012 Proposition 2.4's witness, receipt
148; charpoly Φ₅⁶ — Sage-certified, C2 in the receipt). -/
def sigma : Matrix (Fin 24) (Fin 24) ℤ :=
  !![-2, 0, 0, 0, -2, -1, -1, 0, -1, -1, 0, 0, -1, -2, -1, -1, -2, -2, -2, -2, -2, -1, -1, -3;
     0, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1;
     1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1;
     1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2;
     0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1;
     2, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 3;
     1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1;
     2, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2;
     1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2;
     2, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 1, 3;
     1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2;
     2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2;
     -2, 0, -1, 0, -2, -2, -1, 0, -1, -1, 0, 1, -2, -3, -2, -1, -2, -2, -3, -2, -3, -1, -2, -4;
     -3, -1, -2, -1, -4, -3, -2, -1, -2, -2, 0, -1, -2, -4, -2, -2, -3, -4, -4, -3, -4, -1, -3, -5;
     -4, 1, -1, 0, -3, -3, -1, 0, -1, -1, 0, 0, -2, -4, -3, -2, -3, -4, -4, -3, -4, -2, -2, -6;
     -4, -1, -1, -1, -4, -4, -2, -1, -2, -3, -1, -1, -2, -4, -3, -2, -3, -4, -3, -3, -4, -2, -2, -5;
     -3, 0, -1, 0, -3, -3, -1, 0, -1, -1, 0, -1, -2, -4, -2, -2, -3, -4, -3, -2, -3, -2, -2, -5;
     -4, 0, -2, -1, -3, -3, -2, -1, -2, -2, -1, -1, -2, -3, -2, -2, -3, -4, -4, -2, -4, -2, -3, -5;
     -4, -1, -2, -1, -3, -3, -3, -1, -2, -3, -1, -1, -2, -3, -3, -2, -3, -3, -4, -3, -4, -2, -3, -5;
     -3, 1, -1, 0, -3, -3, -1, 0, -1, -2, 0, 0, -2, -3, -2, -1, -3, -4, -4, -2, -4, -2, -2, -5;
     -4, 0, -1, 0, -3, -3, -2, 0, -2, -2, 0, -1, -2, -4, -3, -2, -4, -4, -4, -3, -4, -2, -3, -6;
     -5, 0, -2, -1, -4, -4, -2, -1, -2, -2, -1, -2, -3, -5, -3, -3, -4, -5, -5, -3, -5, -3, -3, -7;
     -3, 0, -1, 0, -3, -3, -1, -1, -1, -2, 0, 0, -1, -3, -2, -1, -2, -3, -3, -2, -4, -1, -2, -4;
     19, 0, 7, 2, 17, 16, 9, 3, 8, 10, 2, 3, 11, 19, 13, 10, 16, 20, 20, 14, 21, 10, 13, 28]

/-- The golden (Elser–Sloane) endomorphism: `θ = σ + σ⁴`. -/
def theta : Matrix (Fin 24) (Fin 24) ℤ := sigma + sigma ^ 4

/-- **`σ` preserves the Gram form**: `σᵀ·GL·σ = GL` — σ is an isometry of the
Leech lattice (receipt 148, C3). -/
theorem sigma_preserves_gram : sigma.transpose * GL * sigma = GL := by decide +kernel

/-- **`σ` has order 5**: `σ⁵ = 1` (receipt 148, C2). -/
theorem sigma_order_five : sigma ^ 5 = 1 := by decide +kernel

/-- **The golden relation**: `θ² + θ = 1` — θ's minimal polynomial is
`X² + X − 1`, the framework's orbit-a polynomial, as exact integer
matrix arithmetic (receipt 148, C4). -/
theorem golden_relation : theta * theta + theta = 1 := by decide +kernel

/-- **`θ` is Gram-symmetric**: `GL·θ = θᵀ·GL` — θ is self-adjoint for the
Leech quadratic form (receipt 148, C5). -/
theorem theta_gram_symmetric : GL * theta = theta.transpose * GL := by decide +kernel

end ClassicalRH.Confluence.GoldenLeechWitness
