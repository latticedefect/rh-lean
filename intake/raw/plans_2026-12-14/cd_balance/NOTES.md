# cd_balance: Čerednik–Drinfeld at the lattice level, with ∞ as a leg

Tom, 2026-12-14: "what passes at cerdnik frinkeilf or are you forgetting something", then "Yes, build it"; then "identify the
global π with cd_frobenius's adelic one and get it in"; then "prove the γ exists for the class number one primes".

The Lean is in the tree at `Vendor/Whole/Dec14/CdBalance/`, namespace `RH.CdBalance`: `CdBalance.lean` (14 theorems,
6 definitions), `CdGlobal.lean` (15 theorems, 1 definition) and `CdGamma.lean` (15 theorems), all on the standard axioms (`Axioms.lean`, `axioms.out`). It imports `RH.AbsoluteShtuka` (its `LegModification`) and the record's `QuaternionAlgebra.nrd`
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
- The Frey modification (`freyMod_not_balanced`) is not touched: it stays unbalanced, with Szpiro at the legs.

## The global `π` is the adelic `π` (`CdGlobal.lean`; Tom: "identify the global π with cd_frobenius's adelic one and get it in")

`cd_frobenius` works on the class set `ℍ[ℚ]ˣ \ (ℍ ⊗ 𝔸_f)ˣ / U` with an adelic `π`. The FLT tree's
`exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt` gives it at the ramified prime `q'` of a definite
algebra:
- the prime Hecke set at `q'` is the coset `πU`;
- the Hecke matrix is the shift by `π`;
- the lattice of `π` is `{h ∈ R | h = 0 ∨ q' ∣ nrd h}`.

The FLT tree also has `ofFiniteIdele_one` (`Λ̂ ∩ ℍ = Λ`), `ofFiniteIdele_diagonal_mul` (a global element acts by left
multiplication) and `ofFiniteIdele_eq_ofFiniteIdele_iff` (lattices agree iff the ideles differ by the stabilizer).

| theorem | statement |
|---|---|
| `toMatrix_mulLeft`, `det_mulLeft` | `det(x ↦ γx) = nrd(γ)²` |
| `relIndex_map_of_det`, `relIndex_mulLeft` | `[I : f(I)] = |det f|` for invertible `f`; `[I : γI] = nrd(γ)²` |
| `leftMod`, `leftMod_down_up`, `leftMod_balancedInf_iff` | `I ↦ γI` as a modification: `q²` and `1`; balanced with `∞` exactly at `c = 1/q` |
| `classSetShift_mul_of_mem`, `shift_eq_of_mem_primeHeckeSet` | the shift by `n u` (`u ∈ U`) is the shift by `n`; every element of the prime Hecke set gives the shift by `π` |
| `ofFiniteIdele_diagonal` | the lattice of the diagonal idele of `γ` is `γR` |
| **`diag_mem_primeHeckeSet_iff`**, **`diag_mem_primeHeckeSet_iff_nrd`** | **the diagonal image of `γ` is in the prime Hecke set (the coset `πU`) iff `γR` is the lattice of `π`, iff `γR = {h ∈ R \| h = 0 ∨ q' ∣ nrd h}`** |
| `cd_frobenius_global` | under `cd_frobenius`'s hypotheses, for such `γ`: Frobenius sends the place of `c` to the place of `c·γ`, and the Hecke operator at `q'` is the shift by `γ` |
| **`cd_frobenius_global_of_cerednikDrinfeld`** | **on the record's full CD data, for `γ` generating the prime of the Eichler order above `q'`: `diag γ ∈ πU`, and Frobenius on the supersingular places is the shift by the global `γ`** |
| `smul_toAddSubgroup`, **`cd_global_balanced`** | **the same `γ`'s lattice shift `R ↦ γR` has indices `q²`, `1` and is balanced with `∞` as a leg exactly at `c = 1/q`** |

So one `γ` does both jobs. Frobenius on the moduli is the shift `c ↦ c·γ`. The lattice modification `R ↦ γR`, the lattice of
the adelic `π`, balances with the half twist at `∞`.

**Still assumed, not proved:**
- That such a `γ` exists in general. It is proved for the record's two maximal-order families below (`CdGamma.lean`).
- `nrd γ = q'`. It is a hypothesis of `cd_global_balanced`; it is not derived here from the identification.
- A `ℚ`-basis spanning `R`. `IsOrder` gives `FG` and spanning but no explicit basis.

## The global `γ` exists (`CdGamma.lean`; Tom: "prove the γ exists for the class number one primes")

**What the record had.**
- Two explicit maximal orders, each proved maximal:
  - `Lam1 m = ℤ⟨1, i, (1+j)/2, (i+k)/2⟩` in `(−1, −p)`, `p = 4m + 3` (`RH.MaximalLam1.isMaximalOrder_Lam1_vendored`);
  - `Lam0 m = ℤ⟨1, (1+i)/2, (j+k)/2, (i+k)/3⟩` in `(−3, −p)`, `p = 3m + 2` odd (`RH.MaximalLam0.isMaximalOrder_Lam0`).
- Their membership lemmas.
- `jAUnit_hecke_vendored` and `jBUnit_hecke_vendored`: the diagonal image of `j` is in the prime Hecke set.

**Proved here, with no hypothesis on the algebra:**

| theorem | statement |
|---|---|
| `nrd_Lam1_coords`, `jB_mul_witness`, `eq_zero_of_nrd_eq_zero_BB` | the reduced norm on `Lam1` coordinates, `a² + ac + b² + bd + (m+1)(c² + d²)`; the explicit preimage under `j`; definiteness |
| **`jB_smul_Lam1`**, `exists_gamma_Lam1` | **`j·Lam1 m = {h ∈ Lam1 m \| h = 0 ∨ p ∣ nrd h}` for every prime `p = 4m + 3`**, `nrd j = p` |
| `nrd_Lam0_coords`, `jA_mul_witness`, `eq_zero_of_nrd_eq_zero_BA` | the same for `Lam0`: `a² + ab + b² + bd + p(c² + cd) + (m+1)d²` |
| **`jA_smul_Lam0`**, `exists_gamma_Lam0` | **`j·Lam0 m = {h ∈ Lam0 m \| h = 0 ∨ p ∣ nrd h}` for every odd prime `p = 3m + 2`** |
| **`gamma_three`, `gamma_five`, `gamma_seven`** | **at `q' = 3, 5, 7`: the maximal orders `Lam1 0`, `Lam0 1`, `Lam1 1`, each with a global `γ` of reduced norm `q'` generating its prime above `q'`** |
| `cd_shift_jB`, `cd_shift_jA` | with the algebra definite and ramified exactly at `p` (hypothesis): `diag j` is in the prime Hecke set, and the class-set shift by the FLT tree's adelic `π` is the shift by `j` |

**How the proof goes.**
- For `Lam1`: `4 nrd h = (2a + c)² + (2b + d)² + p(c² + d²)`. Since `−1` is not a square mod `p ≡ 3 (mod 4)`, `p ∣ nrd h`
  forces `p ∣ 2a + c` and `p ∣ 2b + d`. The preimage `(2(m+1)s − a) f₀ + (b − 2(m+1)t) f₁ − s f₂ + t f₃` then has integer
  coordinates.
- For `Lam0`: `36 nrd h = (6a + 3b)² + 3(3b + 2d)² + p(…)`. Since `−3` is not a square mod `p ≡ 2 (mod 3)`, `p ∣ 2a + b`
  and `p ∣ 3a + 3b + d`.

**Not reached:**
- `2` and `13`, the other class-number-one primes, are in neither family: `13 ≡ 1 (mod 12)`, and `Lam0 0` at `p = 2` is
  excluded by the record's maximality proof (`p ≠ 2`).
- Each would need an explicit maximal order with a maximality proof: the Hurwitz order in `(−1, −1)` for `2`, and an order
  in a definite algebra ramified at `13`. Neither is in the record.
- `IsDefiniteRamifiedExactlyAt` is still a hypothesis wherever the FLT tree's `π` is used (`cd_shift_jB`, `cd_shift_jA`).
  The existence theorems do not need it.
