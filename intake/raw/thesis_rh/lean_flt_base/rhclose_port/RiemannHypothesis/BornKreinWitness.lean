import ClassicalRH.BrandtData

/-!
# `BornKreinWitness` — the measured witness law's kernel floor at level 167

Tonight's measured chain (instruments 231–233, receipts `sage/_out/23{1,2,3}_*`,
ledger 2026-08-31i–n): the Weil form is statistically the tower average of the
Born–Krein witness `Q₅ = (5/(p−1))·(Tr(sgn(S₂)·Z²) − e²)` — the Krein-signed
trace (the Born rule over the Krein space, NOT the Hilbert space), the
Ward-exact photon subtraction `e²`, and the entropy normalization `S = 5`
(top-half tower mean within 0.15/0.03 SE of `W` at `L = 4/6`; out-of-sample
test 234 registered, not yet run). This file lays the KERNEL floor under that
law at the crystal level 167: the three structural facts every ingredient of
the witness stands on, proved from `ClassicalRH.BrandtData`'s decide-certified
matrix — no numerics, no measurements, no axioms.

## The rebuild rule, discharged

Stands on the THIRD corpus: `ClassicalRH/BrandtData.lean` (read whole) —
`B167`, `B167_threeRegular` (rows sum to 3, decide), `eichlerWeights`,
`D167`, `B167_eichler_relation : B167 * D167 = D167 * B167ᵀ` (decide),
`eichlerWeights_pos`. Nothing here re-proves any of those; each theorem below
is a consequence composed in ordinary matrix algebra (`Matrix.transpose_mul`,
`Matrix.diagonal_transpose`, `mulVec`), Mathlib only. Searched before writing
(terms): `M167`/`Krein` + `Brandt` in all three sibling trees — no existing
symmetrization-of-B167 module (the symmetric object appears only inside
`DelignePSD167*.lean` as `3·D − B·D` for the PSD certificate; the raw
symmetric `B·D` with its Krein reading is not stated anywhere — 0 hits for
`B167 * D167` outside the Eichler relation itself).

## What is proved (pure kernel, this file)

1. `M167_symm` — **the Krein carrier exists**: `M167 := B167 * D167` is
   SYMMETRIC, directly from the Eichler relation (no decide needed). This is
   the integer symmetric form whose congruence class carries the (n₊, n₋)
   Krein signature — the object `sgn(S₂)` is the sign of, since
   `S₂ = D^{-1/2}·M167·D^{-1/2}` is congruent to `M167`.
2. `B167_mulVec_ones` — **the Ward identity as an eigenvector equation**: the
   all-ones vector is an exact eigenvector, `B167 *ᵥ 𝟙 = 3 • 𝟙` — the photon
   at eigenvalue q + 1 = 3, the row-sum identity in the form the witness's
   `e²`-subtraction consumes (instruments 231–233 measured this gate at
   ≤ 1.4·10⁻¹⁴ at every level; here it is exact at 167 by the kernel).
3. `photon_D_mass` — the photon's Eichler mass: `⟨𝟙, 𝟙⟩_D = Σ w = 18`, and
   `ward_D_pairing`: `⟨𝟙, B167·𝟙⟩_D = 3 · 18 = 54` — the crystal's own
   normalization constants for the subtraction, as integers.

## What is NOT proved, named so it cannot be laundered

The Krein SIGNATURE (8, 7) of `M167` — measured throughout the record, load-
bearing for the Born–Krein pairing — is not certified here. Its kernel route
is an explicit congruence witness (rational `P` with `Pᵀ·M167·P` diagonal,
8 positive and 7 negative entries), generated Sage-side like the standing
LDLᵀ certificate of `DelignePSD167Kernel` — a named next brick (Sage-first,
then one decide). The tower-general witness `Z = Σ c_m m^{-1/2} B_p(m)` needs
the Brandt matrices at m > 2, present in no corpus; formalizing the measured
5-law itself waits on instrument 234's out-of-sample verdict (registered
2026-08-31o, not yet run).

Tier: Theorem-grade for the three facts below (pure trio target). Additive
only; no existing file touched.
-/

namespace RiemannHypothesis.BornKreinWitness

open Matrix ClassicalRH.BrandtData

/-- **The Krein carrier**: `M167 = B167 · D167`, the weight-symmetrized
integer form. -/
def M167 : Matrix (Fin 15) (Fin 15) ℤ := B167 * D167

/-- **`M167` is symmetric** — pure algebra from the Eichler relation
`B·D = D·Bᵀ` and the symmetry of the diagonal `D`:
`(B·D)ᵀ = Dᵀ·Bᵀ = D·Bᵀ = B·D`. This is the object whose congruence class
carries the Krein signature; `S₂ = D^{-1/2}·M167·D^{-1/2}` is congruent to
it, so `sgn(S₂)`'s inertia is `M167`'s. -/
theorem M167_symm : M167ᵀ = M167 := by
  unfold M167 D167
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  exact (B167_eichler_relation).symm

/-- The all-ones vector — the photon's raw coordinates. -/
def onesV : Fin 15 → ℤ := fun _ => 1

/-- **THE WARD IDENTITY AS AN EIGENVECTOR EQUATION**: `B167 *ᵥ 𝟙 = 3 • 𝟙` —
the photon is exact at eigenvalue `q + 1 = 3` because the rows sum to 3
(`B167_threeRegular`). This is the identity the witness's `e²` subtraction
consumes; the instruments measured its gate at ≤ 1.4·10⁻¹⁴ per level, and at
167 it is kernel-exact. -/
theorem B167_mulVec_ones : B167 *ᵥ onesV = (3 : ℤ) • onesV := by
  funext i
  have h := B167_threeRegular i
  simp only [Matrix.mulVec, dotProduct, onesV, mul_one, Pi.smul_apply,
    smul_eq_mul]
  simpa using h

/-- The photon's Eichler mass: `⟨𝟙, 𝟙⟩_D = Σᵢ wᵢ = 18`. -/
theorem photon_D_mass : (∑ i : Fin 15, eichlerWeights i) = 18 := by decide

/-- **The Ward pairing value**: `𝟙ᵀ·D167·(B167·𝟙) = 3 · 18 = 54` — the
photon's Rayleigh numerator against the Eichler weights, an integer of the
crystal's own vocabulary (54 = σ₁ + σ₂ = 2·27, the record's stitching
constant). Exact by the row-sum Ward identity and `photon_D_mass`. -/
theorem ward_D_pairing :
    onesV ⬝ᵥ (D167 *ᵥ (B167 *ᵥ onesV)) = 54 := by decide

end RiemannHypothesis.BornKreinWitness
