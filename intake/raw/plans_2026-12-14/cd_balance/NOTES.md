# cd_balance: Čerednik–Drinfeld at the lattice level, with ∞ as a leg

Tom, 2026-12-14: "what passes at cerdnik frinkeilf or are you forgetting something", then "Yes, build it"; then "identify the
global π with cd_frobenius's adelic one and get it in"; then "prove the γ exists for the class number one primes"; then
"we should have this" (for `2` and `13`); then "Yes, build 13"; then "are you building it up from glusing and doing the it with math or just guessing",
"yes derive it from covolumes"; then "Yes, build it" (the absolute shtuka with ∞ as a leg).

The Lean is in the tree at `Vendor/Whole/Dec14/CdBalance/`, namespace `RH.CdBalance`: `CdBalance.lean` (14 theorems,
6 definitions), `CdGlobal.lean` (15 theorems, 1 definition), `CdGamma.lean` (15 theorems), `CdGammaTwo.lean` (24 theorems, 4
definitions) `CdGammaThirteen.lean` (19 theorems, 9 definitions) `CdCovolume.lean` (20 theorems, 6 definitions) and `CdShtuka.lean` (24 theorems, 11 definitions and structures), all on the standard axioms (`Axioms.lean`, `axioms.out`). It imports `RH.AbsoluteShtuka` (its `LegModification`) and the record's `QuaternionAlgebra.nrd`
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
- `degChangeInf` is defined here as a formula. It is derived from covolumes in `CdCovolume.lean` (last section).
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

**Not reached by the two families:** `2` and `13` (`13 ≡ 1 (mod 12)`; `Lam0 0` at `p = 2` is excluded by the record's
maximality proof). Both are done below: `2` from the record's Hurwitz order, `13` from an order built here.
- `IsDefiniteRamifiedExactlyAt` is still a hypothesis wherever the FLT tree's `π` is used (`cd_shift_jB`, `cd_shift_jA`).
  The existence theorems do not need it.

## `γ` at `2`: the Hurwitz order (`CdGammaTwo.lean`; Tom: "we should have this")

**What the record had.** The lattice-collab repository (`intake/raw/lattice_collab`, namespace `DesertOctavian.V172`)
has three files on the Hurwitz order of Hamilton's quaternions:
- `HurwitzOrder`: `IsHurwitz` (integer or half-integer coordinates), closed under `+`, `−`, `·`, `star`, integral norms;
- `HurwitzDivision`: right division with remainder of at most half the norm;
- `HurwitzPrincipal`: `hurwitz_right_ideal_principal`, every nonzero right ideal is generated by an element of smallest
  norm.

They are moved into the tree at `Vendor/Whole/Nov08/LatticeCollab/`. The only changes are the import lines and one
repair per drift, each marked `-- PORT:`:
- `open scoped Quaternion`;
- twelve projection lemmas for `integerQ`, `halfQ`, `hurwitzEmbed`, because at our pin `simp` no longer reduces
  constructor terms of type `Quaternion ℚ`;
- twelve `simp` calls that use those lemmas instead of unfolding the definitions.

No statement changed.

**Searched and not found:** any order in a definite algebra ramified at `13`. The record's explicit algebras are
`(−1, −1)`, `(−1, −167)` and the `Lam0`/`Lam1` families; there is no Pizer-type `(−2, −p)` order.

**Proved** (`CdGammaTwo.lean`):

| theorem | statement |
|---|---|
| `toH`, `ofH`, `nrd_toH` | `Quaternion ℚ` and `ℍ[ℚ, −1, −1]` as one algebra; the record's `nrd` is `Quaternion.normSq` |
| `hurwitzOrder`, `hurwitzOrder_eq_span`, **`isOrder_hurwitzOrder`** | the Hurwitz order as a `ℤ`-submodule of `ℍ[ℚ, −1, −1]`, finitely generated, spanning, an order |
| `sq_sub_gen`, `trd_nrd_int_gen` | integral elements of any `ℍ[ℚ, a, b]` have integral trace and reduced norm (the record's `Lam1` lemma for all `a, b`) |
| `same_parity_of_four_dvd`, **`isMaximalOrder_hurwitzOrder`** | four squares summing to a multiple of `4` have one parity; so an order containing the Hurwitz order is inside it: **maximal** |
| `two_dvd_normForm_iff`, `normForm_hurwitzMul`, `isHurwitzRightIdeal_prime_two` | `2 ∣ normForm c` iff `c₃` and `c₀ + c₁ + c₂` are even; the elements of even norm form a right ideal |
| **`gamma_two`** | **the Hurwitz order is maximal, and `γ·O = {h ∈ O \| h = 0 ∨ 2 ∣ nrd h}` for a global `γ` with `nrd γ = 2`** (from `hurwitz_right_ideal_principal`; `γ` has the smallest norm in the ideal, which contains `1 + i`) |

So `γ` exists at the class-number-one primes `2, 3, 5, 7`; `13` is the next section.

## `γ` at `13`: Pizer's order in `(−2, −13)` (`CdGammaThirteen.lean`; Tom: "Yes, build 13")

**Why a new order.** `13 ≡ 5 (mod 8)` and `13 ≡ 1 (mod 12)`, so neither family reaches it. The record has no order in a
definite algebra ramified at `13` (searched above). For `p ≡ 5 (mod 8)`, Pizer's algebra is `(−2, −p)` with the order
`ℤ⟨(1 + j + k)/2, (i + 2j + k)/4, j, k⟩`. Here that is `B13 = ℍ[ℚ, −2, −13]` and `O13`.

**Quick test (Python, before the Lean).**
- The 16 products of the basis have integer coordinates.
- The trace form `trd(gᵢ gⱼ)` has determinant `−169 = −13²`, so the reduced discriminant is `13`.
- The witness `j · w = h` holds on 200 random coordinates.
- The identity `8 nrd h = 2a² + b² + 13(2(a + b + 2c)² + (2a + b + 4d)²)` holds on 200 random coordinates.
- The squares mod `13` are `0, 1, 3, 4, 9, 10, 12`, and `−2 ≡ 11` is not among them.

**Proved** (`CdGammaThirteen.lean`, no hypothesis on the algebra):

| theorem | statement |
|---|---|
| `mul_formula13`, `mem_O13`, **`isOrder_O13`** | the product of two integer combinations of `g₀ … g₃` in coordinates (integer structure constants); `O13` is an order |
| `dvd13_of_two_sq_add_sq` | `13 ∣ 2u² + w²` forces `13 ∣ u`, `13 ∣ w` (`−2` is not a square mod `13`, by `decide` on `ZMod 13`) |
| `coords13_of_integral`, **`isMaximalOrder_O13`** | an element of an order containing `O13` has integral `trd(x g₀) = x₀ − 13x₂ − 26x₃`, `trd(x g₁) = −(x₁ + 13x₂ + 13x₃)`, `trd(x j) = −26x₂`, `trd(x k) = −52x₃` and `nrd x`. The norm gives `26A² + 13B² + 2X₂² + X₃² = 104 N`, so `13 ∣ X₂, X₃`, and the traces then give integer coordinates. The `2`-part needs no norm condition, because `O13` is its own trace dual at `2`. **Maximal** |
| `nrd_O13_coords`, `eq_zero_of_nrd_eq_zero_B13` | `nrd = 10a² + 5b² + 13(c² + 2d² + ab + ac + bc + 2ad + bd)` in coordinates; definiteness |
| `j13Unit`, `j13_mul_witness`, **`j13_smul_O13`** | `j` is a unit with inverse `−j/13`. `j·O13 = {h ∈ O13 \| h = 0 ∨ 13 ∣ nrd h}`: `13 ∣ nrd h` gives `13 ∣ 2a² + b²`, so `a = 13s`, `b = 13t`, and `j⁻¹h` has coordinates `13s + 13t + 2c`, `−26s − 13t − 4d`, `6s − c + 2d`, `−3t − c + d` |
| **`gamma_thirteen`** | **`O13` is maximal, and a global `γ = j` with `nrd γ = 13` generates its prime above `13`**, in the form of `gamma_two`, `gamma_three`, `gamma_five` and `gamma_seven` |

So **`γ` exists at all five class-number-one primes `2, 3, 5, 7, 13`**, each with its maximal order proved maximal.

**Not done.**
- The `cd_shift` corollary, which needs `IsDefiniteRamifiedExactlyAt` as a hypothesis, is not written for `2` or `13`.
  `diag_mem_primeHeckeSet_iff_nrd` with `gamma_two` or `gamma_thirteen` gives it the same way as `cd_shift_jB`.
- The family `p ≡ 5 (mod 8)` is not stated. The proof uses `13` only through `−2` not being a square mod `13` and
  through the integer witnesses.

## The `∞` leg from covolumes (`CdCovolume.lean`; Tom: "yes derive it from covolumes")

**Why.** `degChangeInf` was a formula typed in by hand: the finite change plus `−(n/2) log c`. Its docstring said
that scaling the form by `c` scales the covolume by `c^{n/2}`, but nothing proved it, so "balanced exactly at `c = 1/q`"
was algebra on that formula. This section derives the term.

**What Mathlib had.**
- `ZLattice.covolume_eq_det`: covolume is `|det|` of a `ℤ`-basis.
- `covolume_div_covolume_eq_relIndex`: covolume ratio = index.
- The `ℤ`-span of a real basis is a `ZLattice`: `Basis.restrictScalars ℤ` with the `ZSpan` instances.
- `ZLattice.covolume_comap` only for measure-preserving maps. It is not used.

**Proved** (`CdCovolume.lean`, standard axioms):

| theorem | statement |
|---|---|
| `covolume_span`, `scaleBasis`, **`covolume_scaleBasis`** | the `ℤ`-span of a real basis `w` of `ℝⁿ` has covolume `\|det w\|`; scaling the basis by `s` multiplies it by `\|s\|ⁿ` |
| **`log_covolume_sub_scale`**, **`degChangeInf_eq_log_covolume`** | for real lattices `L' ≤ L` with the form on `L'` scaled by `c > 0` (the lattice `√c·L'`): `log covol L − log covol (√c·L') = −log [L : L'] − (n/2) log c`. So `degChangeInf E n c` **is** the drop in log covolume (the change of Arakelov degree `−log covol`) |
| `realScale`, `realEmb`, `repr_basisOneIJK`, **`sum_sq_realEmb`** | for `a, b < 0`, the coordinates of `ℍ[ℚ, a, b]` scaled by `1, √−a, √−b, √(ab)` embed it in `ℝ⁴`, and the Euclidean form there is `nrd` |
| `coordMatrix`, `of_realEmb`, `prod_realScale`, `det_realEmb`, `det_coordMatrix_ne_zero`, `basisOfDet`, `realBasis`, **`covolume_realBasis`** | a lattice with `ℚ`-basis `v` becomes the real lattice spanned by `realEmb ∘ v`, with covolume `\|det C(v)\|·ab` (`C` = coordinates in `1, i, j, k`) |
| `coordMatrix_mulRight`, `det_coordMatrix_mulRight`, **`covolume_realBasis_mulRight`** | `C(vπ) = C(v)·Mᵀ` with `M` the matrix of `x ↦ xπ`, so the real lattice of `Iπ` has covolume `nrd(π)²·covol I`. This comes from `det_mulRight`, not from the index |
| `covolume_cd_scaled`, **`cd_covolume_balanced_iff`** | `covol (√c·Iπ) = c²q²·covol I`, so `√c·Iπ` and `I` have the same covolume **exactly when `c = q⁻¹`** |
| **`cdMod_degChangeInf_eq_covolume`** | `degChangeInf (cdMod …) 4 c = log covol I − log covol (√c·Iπ)` for the real lattices |

**Reading.**
- With `∞` as a leg, "balanced" means the covolume is preserved.
- For Čerednik–Drinfeld, that holds exactly at the scale where `x ↦ xπ/√q` is an isometry of the definite form.
- The `1/2` in `q^{−1/2}` is `n/2` with `n = 4`, together with `det(x ↦ xπ) = q²`.

**Not stated.**
- That `realEmb` maps `AddSubgroup.closure (range bI)` onto the real lattice of `bI`. `cdMod` lives in `ℍ[ℚ, a, b]`,
  and the bridge to the real lattices is the numerical identity `cdMod_degChangeInf_eq_covolume`.
- The case where neither lattice contains the other (`L ⊓ L'` as a `ZLattice`).
- Gluing: the lattices are still not tied to `GluedGenus`, which holds counts, not lattices.

## The absolute shtuka with `∞` as a leg (`CdShtuka.lean`; Tom: "Yes, build it")

**Why.** `RH.AbsoluteShtuka.AbsShtuka` asks for balance at the finite primes, and the Čerednik–Drinfeld shift misses that
by `2 log q`. With `∞` as a leg, balance is now read off the covolume (previous section). That is a derived notion, not
one chosen so that the shift passes.

**Definitions.**
- `InfModification ι`: a `LegModification` of `ℝ^ι` whose lattices are spans of real bases `v` (for `L`) and `w` (for
  `L'`), with `L' ≤ L`, and a scale `c > 0` of the form at `∞` on `L'`.
- `InfModification.BalancedInf`: `covol L = covol (√c·L')`.
- `AbsShtukaInf ι`: an `InfModification` with one leg, `BalancedInf`, and the four fields of `AbsShtuka`: `moduli`,
  `cls`, `counted`, `frobenius : moduli.FrobeniusEquation`.
- `AbsShtukaInf.ofInf`: an `AbsShtukaInf` from a balanced one-leg modification plus those four inputs.

**Proved** (standard axioms):

| theorem | statement |
|---|---|
| **`InfModification.balancedInf_iff`** | `BalancedInf ↔ degChangeInf = 0` (by `degChangeInf_eq_log_covolume`) |
| `AbsShtukaInf.degChangeInf_eq_zero` | an absolute shtuka with `∞` as a leg has `degChangeInf = 0` |
| `realEmbHom`, `realEmb_mem_span`, `realBasis_apply`, `range_realBasis` | `realEmb` is additive and maps the `ℤ`-span of `v` into the real lattice of `v` |
| `coordMatrix_mulLeft`, `det_coordMatrix_mulLeft`, **`covolume_realBasis_mulLeft`** | the left shift `x ↦ γx`: coordinates `C(γv) = C(v)·Mᵀ`, covolume times `nrd(γ)²` (`det_mulLeft`) |
| `det_coordMatrix_ne_zero_of_isOrder` | the four generators of an order span `ℍ[ℚ, a, b]` over `ℚ`, so their coordinate determinant is nonzero |
| `cd_le`, **`cd_relIndex`** | `γO ⊆ O` on the real lattices, and the index `[O : γO] = q²` **read off the covolume ratio** |
| `cdInfMod`, `cdInfMod_down_up`, **`cdInfMod_balancedInf`**, `cdInfMod_not_balanced` | the Čerednik–Drinfeld modification (`L` = real lattice of `O`, `L'` = that of `γO`, `legs = {q}`, scale `q⁻¹`): `down = q²`, `up = 1`, balanced with `∞` as a leg, not at the finite legs |
| **`exists_cdInfMod`** | for any order `O = span ℤ v` of a definite `ℍ[ℚ, a, b]` and a unit `γ` with `nrd γ = q` prime and `γO = {h ∈ O \| h = 0 ∨ q ∣ nrd h}`, the modification exists with all of the above (`IsCdInf`) |
| `v13`, `vLam1`, `vLam0`, `vHurwitz`, `span_v13`, `span_vLam1`, `span_vLam0` | the generators of the five orders |
| **`cd_inf_two`, `cd_inf_three`, `cd_inf_five`, `cd_inf_seven`, `cd_inf_thirteen`** | **at `q' = 2, 3, 5, 7, 13`, from `gamma_two` … `gamma_thirteen`: the Čerednik–Drinfeld modification of the Hurwitz order, `Lam1 0`, `Lam0 1`, `Lam1 1`, `O13` by its `γ`, balanced with `∞` as a leg at scale `1/q'`** |

**So.** At all five class-number-one primes, the Čerednik–Drinfeld shift is a modification with `∞` as a leg, balanced
in the covolume sense, with no hypothesis. To be an `AbsShtukaInf` it still needs the moduli, the class map, the count
and the Frobenius equation (`AbsShtukaInf.ofInf`).

**Not built.**
- The moduli and Frobenius equation of the quaternion class set.
  - The record has the Čerednik–Drinfeld Frobenius only pointwise (`cd_frobenius_of_cerednikDrinfeld`).
  - That rests on the record's CD data, including `IsDefiniteRamifiedExactlyAt`, which has no proved instance.
  - The Drinfeld–Lafforgue form (`FrobeniusEquation`: every Hecke eigensystem is a Galois representation) for the class
    set would need Eichler–Shimura or Jacquet–Langlands for these orders. Neither is in the record.
- With class number one, the class set has one class, but the neighbour counts (`ℓ + 1` ideals of norm `ℓ`) are not
  proved here.
- Lattices that do not contain one another. E8's Kneser neighbours are of that kind, so `e8Shtuka` is not yet an
  `AbsShtukaInf`.
- The lattices tied to `GluedGenus`.
