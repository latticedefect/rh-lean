import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# `GoldenCycleWitness` — the golden mode IS the Fricke 2-cycles (receipt 140)

Transcribed verbatim from `sage/_out/140_golden_cycle_witness_feed.json`
(2026-07-03; all identities exact in Sage, 5/5). At level 167: `B` is the
Brandt matrix `B₂(167)` and `W` the Fricke involution `B₁₆₇(167)` — a
permutation swapping exactly the classes {4, 6} and {7, 8} (the isometric
form-twins of receipt 132). The golden block ker(B² + B − 1) has the
TERNARY basis

  `v₁ = e₄ − e₆`,  `v₂ = e₇ − e₈`

— **the antisymmetric differences of the two Fricke-swapped pairs**: the
golden mode literally IS the involution's 2-cycles (Tom's "the golden
prime is the cycle" at its 167 instance, as kernel arithmetic). The
certificates: the golden relation `(B² + B − 1)vᵢ = 0`, the Fricke parity
`W·vᵢ = −vᵢ` (the −1 sector = the matter side, receipt 138), `W² = 1`,
and `WB = BW`. Statements fixed by the ledger (receipt 140); fillers may
not alter the literals — tactic adjustments only, reported verbatim.
-/

namespace ClassicalRH.Confluence.GoldenCycleWitness

open Matrix

/-- The Brandt matrix `B₂(167)` (receipt 140's literal; concordant with
`ClassicalRH.BrandtData.B167`). -/
def B : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1;
     0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-- The Fricke involution `W₁₆₇ = B₁₆₇(167)` — the permutation fixing
eleven classes and swapping {4, 6} and {7, 8} (receipt 140's literal). -/
def W : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The first golden basis vector: `v₁ = e₄ − e₆` (the {4, 6} 2-cycle's
difference). -/
def v1 : Fin 15 → ℤ := ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The second golden basis vector: `v₂ = e₇ − e₈` (the {7, 8} 2-cycle's
difference). -/
def v2 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

/-- **The golden relation on both cycle vectors**: `(B² + B − 1)vᵢ = 0` —
the 2-cycle differences satisfy the golden minimal polynomial (orbit-a,
`x² + x − 1`). -/
theorem golden_relation :
    B *ᵥ (B *ᵥ v1) + B *ᵥ v1 - v1 = 0 ∧
    B *ᵥ (B *ᵥ v2) + B *ᵥ v2 - v2 = 0 := by
  refine ⟨by decide, by decide⟩

/-- **The Fricke parity of the golden mode**: `W·vᵢ = −vᵢ` — both cycle
vectors lie in the −1 (matter/curved) sector, receipt 138's 167 row as
kernel fact. -/
theorem fricke_parity : W *ᵥ v1 = -v1 ∧ W *ᵥ v2 = -v2 := by
  refine ⟨by decide, by decide⟩

/-- The Fricke matrix is an involution: `W² = 1`. -/
theorem fricke_involution : W * W = 1 := by decide

/-- The Fricke involution commutes with the Brandt operator: `WB = BW`. -/
theorem fricke_commutes : W * B = B * W := by decide

end ClassicalRH.Confluence.GoldenCycleWitness
