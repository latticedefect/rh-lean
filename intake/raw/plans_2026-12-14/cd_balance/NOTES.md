# cd_balance: Čerednik–Drinfeld at the lattice level, with ∞ as a leg

Tom, 2026-12-14: "what passes at cerdnik frinkeilf or are you forgetting something", then "Yes, build it".

The Lean is in the tree at `Vendor/Whole/Dec14/CdBalance/CdBalance.lean`, module `Vendor.Whole.Dec14.CdBalance.CdBalance`,
namespace `RH.CdBalance`: 14 theorems and 6 definitions, all on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`,
`axioms.out`). It imports `RH.AbsoluteShtuka` (its `LegModification`) and the record's `QuaternionAlgebra.nrd`
(`Definitions/Def_QuaternionAlgebra_ReducedNorm.lean`), and changes neither.

## What the record had

`../absolute_shtuka/NOTES.md`, "What is missing, and what fails", item C and test 1:
- **passes at the moduli level**: `cd_frobenius` and `cd_frobenius_of_cerednikDrinfeld` (the one-leg modification at `p` is
  the shift `c ↦ c·π`, and Frobenius sends the supersingular place of `c` to that of `c·π`, the CD data as hypotheses);
  `RH.OggShtuka.frob_involution_of_cerednikDrinfeld`; Atkin–Lehner commuting with Frobenius;
- **fails at the lattice level, not proved**: "Right multiplication by `π` has determinant `nrd(π)² = q'²`, so
  `[I : Iπ] = q'²` … standard but not proved here"; rescaling by `ℚ×` moves the degree of a rank-4 lattice by multiples of
  `4 log q'` and cannot fix the remaining `2 log q'`; "the likely fix is to let the metric at ∞ change too (∞ as a leg;
  `π` is a similitude with factor `q'`). Not done."

## Proved

| theorem | statement |
|---|---|
| `toMatrix_mulRight`, **`det_mulRight`** | the matrix of `x ↦ x·π` on `ℍ[R, a, b]` in `1, i, j, k`; **`det(x ↦ x·π) = nrd(π)²`**, over any commutative ring |
| `nrd_mul` | `nrd(y x) = nrd(y) nrd(x)` |
| **`relIndex_mulRight`** | **for `I` spanned by a `ℚ`-basis with `Iπ ⊆ I`: `[I : Iπ] = nrd(π)²`** (Mathlib's `AddSubgroup.relIndex_eq_abs_det`) |
| `cdMod`, `cdMod_down_up`, `cdMod_degChange` | the shift as a `LegModification`: `L = I`, `L' = Iπ`, legs the primes of `q = nrd π`; `down = q²`, `up = 1`; change of degree `−2 log q` |
| `cdMod_not_balanced` | balanced at the finite legs only when `q = 1` |
| `rescale_cannot_balance` | `4 log |t| ≠ 2 log q` for `t ∈ ℚ×` and `q` not a square: no rational rescaling closes the gap, half a step is missing |
| `degChangeInf` | the change of degree with `∞` as a leg: finite part `− (n/2) log c`, for the form at `∞` scaled by `c` (lengths by `√c`) |
| **`cdMod_balancedInf_iff`** | **with `∞` as a leg the shift is balanced exactly when `c = q⁻¹`** |
| `cd_length_scale` | `√(q⁻¹) = q^{−1/2}`: the half twist |
| `nrd_mulRight_div` | `nrd(x·π)/nrd(π) = nrd(x)`: with the form at `∞` divided by `q`, `x ↦ x·π` is an isometry `(I, nrd) → (Iπ, nrd/q)` |
| `nrd_piOneI`, `lip_mul_le`, **`lipschitz_shift`** | test 1 at `q' = 2`: the Lipschitz order `ℤ⟨1, i, j, k⟩`, `π = 1 + i`: `[I : Iπ] = 4`, `[Iπ : Iπ] = 1`, change `−2 log 2`, not balanced, balanced with `∞` as a leg exactly at `c = 1/2` |

## Reading

The Čerednik–Drinfeld shift is balanced once `∞` is a leg and the metric there takes the half twist `q^{−1/2}`, the scale
at which `π/√q` is an isometry. That is the normalization of the spin circle (`RH.FreyStitch.spin_circle`: Frobenius roots
of absolute value `√q`, `α/√q` on the unit circle), and the `1/2` the record reads as the critical line.

## Not done

- The Hurwitz order (the maximal order at `q' = 2`): its basis has half-integers; test 1 is run on the Lipschitz order.
- `degChangeInf` is a formula; Mathlib's `ZLattice.covolume_comap` covers measure-preserving maps only, so the archimedean
  term is not derived from covolumes here. Its meaning in Lean is `nrd_mulRight_div` (the isometry).
- The global `π` here and the adelic `π` of `cd_frobenius` are not identified; the moduli-level and lattice-level
  statements stand side by side.
- The Frey modification (`freyMod_not_balanced`) is not touched: it stays unbalanced, with Szpiro at the legs.
