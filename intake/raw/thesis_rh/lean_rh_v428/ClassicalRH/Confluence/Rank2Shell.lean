import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# `Rank2Shell` — the rank-2 (Dedekind–Weber) route's exact witnesses

Formalizes the exact integer/rational facts of `proof.md`'s "THE RANK-2 CHASE"
registration and receipt 110 (2026-07-02): the hexagonal (Eisenstein, A₂) and
square (Gaussian, ℤ²) lattices — the two h = 1 CM lattices sitting at the
Ricci-surgery shed — carry `Z_Λ = 6·ζ·L(χ₋₃)` and `Z_Λ = 4·ζ·L(χ₋₄)`, with:

* `L0_chi3`, `L0_chi4` — the special values `L(0,χ₋₃) = 1/3`, `L(0,χ₋₄) = 1/2`
  as exact finite sums (`L(0,χ) = −(1/q)Σ χ(a)·a`).
* `prefactor_hex`, `prefactor_sq` — the Dedekind–Weber prefactors as special
  values: `2/L(0,χ₋₃) = 6 = K₂` (the unit hexagon), `2/L(0,χ₋₄) = 4`.
* `hex_pairing` — `G·G′ = 3·1` for `G = [[2,1],[1,2]]`, `G′ = [[2,−1],[−1,2]]`
  (i.e. `3·G⁻¹ = G′`: the dual lattice, integrally rescaled).
* `hex_isodual` — `Uᵀ·G′·U = G` with `U = diag(1,−1)`: **A₂ is isodual** — the
  functional equation as literal lattice self-similarity (receipt 110-C).
* `sq_selfdual` — the square lattice's disc-1 pairing `Gsq·Gsq = 1·1` (its
  Gram is the identity; self-duality is definitional — recorded for
  parallelism with `hex_pairing`).

Shell-count witnesses (`r(n) = 6Σ_{d|n}χ₋₃(d)`, 0 failures/2000) remain
Sage-side (receipt 110-A); a kernel-checked finite witness needs the
box-completeness lemma and is left to a later pass. Statements fixed by the
ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.Rank2Shell

open Matrix

/-- The A₂ (hexagonal/Eisenstein) Gram matrix. -/
def Ghex : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

/-- The rescaled dual Gram: `3·Ghex⁻¹`. -/
def Ghex' : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The change of basis realizing isoduality. -/
def U : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- `L(0,χ₋₃) = 1/3`: the exact finite sum `−(1/3)(χ(1)·1 + χ(2)·2)` with
`χ₋₃(1) = 1, χ₋₃(2) = −1`. -/
theorem L0_chi3 : -(1 / 3 : ℚ) * (1 * 1 + (-1) * 2) = 1 / 3 := by norm_num

/-- `L(0,χ₋₄) = 1/2`: the exact finite sum `−(1/4)(χ(1)·1 + χ(2)·2 + χ(3)·3)`
with `χ₋₄(1) = 1, χ₋₄(2) = 0, χ₋₄(3) = −1`. -/
theorem L0_chi4 : -(1 / 4 : ℚ) * (1 * 1 + 0 * 2 + (-1) * 3) = 1 / 2 := by
  norm_num

/-- The hexagonal Dedekind–Weber prefactor: `2/L(0,χ₋₃) = 6` — the unit count
of `ℤ[ω]` = `K₂` = the Eichler weight `2w` at `j = 0`. -/
theorem prefactor_hex : (2 : ℚ) / (1 / 3) = 6 := by norm_num

/-- The square prefactor: `2/L(0,χ₋₄) = 4` — the unit count of `ℤ[i]`. -/
theorem prefactor_sq : (2 : ℚ) / (1 / 2) = 4 := by norm_num

/-- `Ghex · Ghex′ = 3·1`: the rescaled dual pairs against the Gram to the
discriminant — `3·Ghex⁻¹` is integral. -/
theorem hex_pairing : Ghex * Ghex' = (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

/-- **A₂ is isodual**: `Uᵀ·Ghex′·U = Ghex` — the rescaled dual lattice is
integrally equivalent to the lattice itself (the functional equation as
lattice self-similarity; receipt 110-C exact). -/
theorem hex_isodual : U.transpose * Ghex' * U = Ghex := by
  decide

/-- The square (Gaussian, ℤ²) Gram matrix — the identity. -/
def Gsq : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

/-- The square lattice's discriminant-1 pairing, parallel to `hex_pairing`:
`Gsq · Gsq = 1·1` — the rescaled dual of `ℤ²` is `ℤ²` itself with
discriminant 1 (self-duality here is definitional: the Gram IS the identity;
this theorem records only the disc-1 pairing, the honest content —
review-corrected 2026-07-02 from an earlier `1·1 = 1` over-claim). -/
theorem sq_selfdual : Gsq * Gsq = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

end ClassicalRH.Confluence.Rank2Shell
