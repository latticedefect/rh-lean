# cd_balance: Čerednik–Drinfeld at the lattice level, with ∞ as a leg

Tom, 2026-12-14: "what passes at cerdnik frinkeilf or are you forgetting something", then "Yes, build it"; then "identify the
global π with cd_frobenius's adelic one and get it in"; then "prove the γ exists for the class number one primes"; then
"we should have this" (for `2` and `13`); then "Yes, build 13"; then "are you building it up from glusing and doing the it with math or just guessing",
"yes derive it from covolumes"; then "Yes, build it" (the absolute shtuka with ∞ as a leg); then "Yes, extend it" (to lattices that do not contain
one another, so that E8 is an instance); then "Yes, start it" (class number one and the `ℓ + 1` count, after
`plans_2026-12-15/gluing_audit/`); then, redirected to the all-levels supersingular genus, "wire it".

The Lean is in the tree at `Vendor/Whole/Dec14/CdBalance/`, namespace `RH.CdBalance`: `CdBalance.lean` (14 theorems,
6 definitions), `CdGlobal.lean` (15 theorems, 1 definition), `CdGamma.lean` (15 theorems), `CdGammaTwo.lean` (24 theorems, 4
definitions) `CdGammaThirteen.lean` (19 theorems, 9 definitions) `CdCovolume.lean` (20 theorems, 6 definitions) `CdShtuka.lean` (47 theorems, 18 definitions and structures) `CdClassOne.lean` (15 theorems, 2 definitions) and `CdSSGenus.lean` (13 theorems, 3 definitions and structures), all on the standard axioms (`Axioms.lean`, `axioms.out`). It imports `RH.AbsoluteShtuka` (its `LegModification`) and the record's `QuaternionAlgebra.nrd`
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

## The absolute shtuka with `∞` as a leg (`CdShtuka.lean`; Tom: "Yes, build it", "Yes, extend it")

**Why.** `RH.AbsoluteShtuka.AbsShtuka` asks for balance at the finite primes, and the Čerednik–Drinfeld shift misses that
by `2 log q`. With `∞` as a leg, balance is now read off the covolume. That is a derived notion, not one chosen so that
the shift passes.

**Definitions.**
- `scaleLattice L s` is `s·L`, the pullback of `L` by `x ↦ s⁻¹x` (Mathlib's `ZLattice.comap`).
- `InfModification ι` is a `LegModification` of `ℝ^ι` whose lattices are any two lattices `Lz`, `L'z`: discrete and
  spanning, Mathlib's `IsZLattice`, carried as instance fields. Neither has to contain the other. It also carries a
  scale `c > 0` of the form at `∞` on `L'`.
- `InfModification.BalancedInf` is `covol L = covol (√c·L')`.
- `AbsShtukaInf ι` is an `InfModification` with one leg, `BalancedInf`, and `AbsShtuka`'s `moduli`, `cls`, `counted` and
  `frobenius : moduli.FrobeniusEquation`. `AbsShtukaInf.ofInf` builds one from those inputs.
- `mapLeg` is a `LegModification` read through an injective additive map. `realLat n H` is the image in `ℝⁿ` of a
  subgroup of `ℚⁿ`.

**Proved** (standard axioms):

| theorem | statement |
|---|---|
| **`covolume_scaleLattice`** | for **any** lattice `L` of `ℝ^ι`, `covol (s·L) = \|s\|ⁿ covol L` (an arbitrary `ℤ`-basis, `ZLattice.covolume_eq_det`, `Basis.ofZLatticeComap`) |
| `span_inf_eq_top` | if `L` spans and `[L : L ⊓ L']` is finite, then `L ⊓ L'` spans (`AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero`) |
| **`InfModification.degChangeInf_eq_covolume`** | for any two lattices, `degChangeInf = log covol L − log covol (√c·L')`, from `covol (L ⊓ L') = [L : L ⊓ L'] covol L = [L' : L ⊓ L'] covol L'` |
| **`InfModification.balancedInf_iff`**, `AbsShtukaInf.degChangeInf_eq_zero` | `BalancedInf ↔ degChangeInf = 0` |
| `relIndex_map_inf_left/right`, `mapLeg_down`, `mapLeg_up` | injective maps keep the indices |
| `castR`, `mem_realLat`, `discreteTopology_of_int`, `span_top_of_smul_single` | real lattices from `ℚⁿ`: discrete when the coordinates lie in `N⁻¹ℤ`, spanning when they contain `c·eᵢ` |
| `e8_disc`, `e8_span`, `e8_zlat`, `e8_disc'`, `e8_relIndex`, `e8_zlat'` | E8 and its `p`-neighbour are lattices of `ℝ⁸`: E8 has integer coordinates and contains `2eᵢ`; the neighbour has coordinates in `p⁻¹ℤ`, and `E8 ⊓ L'` has index `p` in E8 |
| `e8InfMod`, `e8InfMod_down_up`, **`e8InfMod_balancedInf`** | E8's Kneser step at `p` read in `ℝ⁸`, scale `1`: `down = up = p`, so the covolume is preserved |
| **`e8ShtukaInf`**, `e8ShtukaInf_balanced` | **E8 at every prime `p` is an `AbsShtukaInf`, with no hypothesis**: the genus of rank 8 (one class, `e8Neighbours p` neighbours) and `globalHolonomy_rank8`. It is balanced both at the finite leg and with `∞` as a leg |
| `realEmbHom`, `realEmb_mem_span`, `realBasis_apply`, `range_realBasis`, `coordMatrix_mulLeft`, `det_coordMatrix_mulLeft`, `covolume_realBasis_mulLeft`, `det_coordMatrix_ne_zero_of_isOrder` | the quaternion real lattices under the left shift `x ↦ γx`: covolume times `nrd(γ)²` |
| `cd_le`, **`cd_relIndex`** | `γO ⊆ O` on the real lattices; `[O : γO] = q²` read off the covolume ratio |
| `cdInfMod`, `cdInfMod_down_up`, **`cdInfMod_balancedInf`**, `cdInfMod_not_balanced`, **`exists_cdInfMod`** | the Čerednik–Drinfeld modification of any order of a definite algebra by a `γ` generating its prime above `q`: `legs = {q}`, `down = q²`, `up = 1`, scale `q⁻¹`, balanced with `∞` as a leg, not at the finite legs |
| **`cd_inf_two`, `cd_inf_three`, `cd_inf_five`, `cd_inf_seven`, `cd_inf_thirteen`** | that modification at `2, 3, 5, 7, 13` for the Hurwitz order, `Lam1 0`, `Lam0 1`, `Lam1 1`, `O13` |

**So.**
- `AbsShtukaInf` has instances with no hypothesis: **E8 at every prime** (`e8ShtukaInf`).
- At all five class-number-one primes, the Čerednik–Drinfeld shift is a modification balanced with `∞` as a leg, with no
  hypothesis.
- So the definition has one class of instances where `∞` is not needed (E8: finite and `∞` balance agree at scale `1`)
  and one where only `∞` balances (CD: `down = q² ≠ 1 = up`).

**Not built.**
- The moduli and Frobenius equation of the quaternion class set. Without them the Čerednik–Drinfeld modification is not
  an `AbsShtukaInf` (`AbsShtukaInf.ofInf` takes them as inputs).
  - The record has the CD Frobenius only pointwise, on CD data that include `IsDefiniteRamifiedExactlyAt`, which has no
    proved instance.
  - The `FrobeniusEquation` form would need Eichler–Shimura or Jacquet–Langlands for these orders.
- With class number one, the neighbour counts (`ℓ + 1` ideals of norm `ℓ`) are not proved.
- The lattices tied to `GluedGenus`: E8's class map is the constant one, as in `e8Shtuka`.

## Class number one (`CdClassOne.lean`; Tom: "Yes, start it")

**Why.** The gluing audit (`plans_2026-12-15/gluing_audit/NOTES.md`, items 2–4) found what stands between the
Čerednik–Drinfeld modification and a full `AbsShtukaInf` at `2, 3, 5, 7, 13`:
- class number one in the FLT tree's sense: `ClassSet (finiteIdeleStabilizer O)` has one element;
- the Brandt count `ℓ + 1`.

**Looked up first.**
- The record: no class-number or Euclidean statement for these orders. lattice_collab has the Hurwitz order's
  `exists_hurwitz_near` (distance `≤ 1/2`) and `hurwitz_right_ideal_principal`, in its own notion of ideal. A thesis
  note (`thesis_lean_framework/Framework/Brandt/Order167FromHurwitz.lean`) records that norm-Euclid fails at `167`.
- Alpöge (Tom: "doesn't leveant and open AI have this already"): our grh-compact port (`Ports/GrhCompact`, 796 files)
  and a code search of `lsernau/grh-lean` have no quaternion orders and no Brandt. The only class-number result is
  `classNumber_le`, a bound for number fields.
- OpenAI: our ERH port (`Ports/OpenaiErh`, 1346 files) has no quaternion orders. `openai/math` has
  `lean/OAI/NumberTheory/Quaternion/Arithmetic/`, 230 files on adelic groups, strong approximation, compactness,
  covolumes and Minkowski frames. Its file names and a code search show no class number, maximal order, Euclidean
  division or Brandt count. Their contents were not read.

**Quick test** (Python, numeric): the covering radius of each order under `nrd`, i.e. the largest distance from a point
of `ℍ ⊗ ℝ` to the order.

| prime | order | covering radius |
|---|---|---|
| 2 | Hurwitz | `0.5` |
| 3 | `Lam1 0` | `0.667` |
| 5 | `Lam0 1` | `0.800` |
| 7 | `Lam1 1` | `≈ 1.109` |
| 13 | `O13` | `≈ 2.19` |

So `2, 3, 5` are norm-Euclidean (`< 1`), and `7, 13` are not. This agrees with the literature (Fitzgerald: the
norm-Euclidean maximal orders over `ℚ` have discriminant `2, 3, 5`).

**Proved** (standard axioms; the FLT theorems used are closed in the tree):

| theorem | statement |
|---|---|
| `IsNormEuclidean`, `nrd_pos_of_ne_zero`, `nrd_smul_rat`, `mul_star_eq_nrd`, `star_mul_eq_nrd`, `unitOfNe` | the Euclidean condition (`∀ x, ∃ q ∈ O, nrd (x − q) < 1`); definiteness; a nonzero element is a unit with inverse `x̄ / nrd x` |
| `exists_natCast_smul_mem_of_mem_ofFiniteIdele`, `exists_natCast_mem_ofFiniteIdele` | the lattice `L` of an idele has `N·L ⊆ O` for some `N ≠ 0`, so its norms are discrete. It also contains some `N ≠ 0`, so `L ≠ 0` (FLT's `exists_ne_zero_natCast_smul_mem_finiteAdeleBox`, `mul_mem_finiteAdeleBox`) |
| **`principal_of_isNormEuclidean`** | norm-Euclidean `O` of a definite algebra ⇒ `ofFiniteIdele O g = γ • O` for a unit `γ`: an element of least norm in `L \ 0` generates `L` |
| **`classSet_eq_of_isNormEuclidean`**, **`subsingleton_classSet_of_isNormEuclidean`** | ⇒ every idele is in the class of `1`, so `ClassSet (finiteIdeleStabilizer O)` has one element (`ofFiniteIdele_diagonal_mul`, `ofFiniteIdele_one`, `ofFiniteIdele_eq_ofFiniteIdele_iff`) |
| `isNormEuclidean_hurwitzOrder`, **`classNumberOne_two`** | the Hurwitz order: distance `≤ 1/2` from `exists_hurwitz_near`; class number one |
| `isNormEuclidean_Lam1_zero`, **`classNumberOne_three`** | `Lam1 0`: round `j, k` to `½ℤ` (with `f₂`, `f₃`), then `1, i` to `ℤ`, giving distance `≤ 7/8`; class number one |

**Next: redirected** (Tom, during this step: "why are you using old math brandt counts", "we have better math",
"we've already shonw it at all levels and generalized it you're missing the math that connects this").
- The per-prime route is on hold: `5` by hexagonal rounding, `7` and `13` by Dedekind–Hasse, and a Brandt `ℓ + 1` count.
- The record already has the all-levels form on the supersingular side:
  - `ssGenus`: the supersingular places as a `GluedGenus`, where gluing at `p` is Frobenius by definition, with no
    Brandt and no (G);
  - `ramanujan_every_level` and `ssHeckeMatrixC_balance` (`Vendor/Nov19/FLTRamanujanLevels.lean`);
  - `ssHeckeMatrixC_col_sum`: column sums `ℓ + 1`.
- What is missing is the connection from the Čerednik–Drinfeld lattices (`γ`, the real lattices of `CdShtuka`) to that
  genus at every level.
- `CdClassOne` stays as a proved join of the quaternion class set with Euclidean division at `2` and `3`.

## The Čerednik–Drinfeld shtuka on the supersingular genus (`CdSSGenus.lean`; Tom: "wire it")

**Why.** Tom: "why are you using old math brandt counts", "we have better math", "we've already shonw it at all levels
and generalized it you're missing the math that connects this". The record's supersingular genus
`RH.GluedGenus.ssGenus` glues the supersingular places directly:
- its gluing at the characteristic `q'` is Frobenius on the places by definition (`ssFrobMatrixC`);
- at `ℓ ≠ q'` it is the supersingular `ℓ`-correspondence, where `ramanujan_ssGenus` (from
  `ramanujan_every_level`) gives Ramanujan at every prime.

So the moduli of the Čerednik–Drinfeld shtuka should be that genus, not a Brandt module. The connecting math is the
record's Čerednik–Drinfeld theorem with the global `γ` (`cd_frobenius_global_of_cerednikDrinfeld`): through the
Deuring matching `e : ClassSet ≃ ssPlaces`, Frobenius on the places is the shift of classes by `γ`.

**Proved** (standard axioms; the Čerednik–Drinfeld data and the FLT tree's statements stay hypotheses, as in the record):

| theorem | statement |
|---|---|
| `AbsShtukaInfPt`, `AbsShtukaInfPt.degChangeInf_eq_zero` | the absolute shtuka with `∞` as a leg in Čerednik–Drinfeld form: as `AbsShtukaInf`, with the Frobenius equation at the leg in point form (`PointFrobeniusAt`), the map `Φ` of points part of the type |
| **`ssGenus_nbr_self`** | in the supersingular genus, `nbr q' i j = [Frob i = j]`: gluing at the characteristic is Frobenius |
| **`ssGenus_pointFrobeniusAt_of_shift`**, `ssGenus_hecke_shift` | if Frobenius is `e ∘ τ₀ ∘ e⁻¹`, the supersingular genus satisfies `PointFrobeniusAt q'` with `Φ` the geometric Frobenius of the places, and glues `e c` to `e (τ₀ c)` with count `1` |
| `isCdInf_cdInfMod`, `IsCdInf.L_ne_L'`, `cdCls`, `cdCls_self`, `cdCls_of_ne` | the Čerednik–Drinfeld modification is `IsCdInf`; its lattices differ; the class map `L ↦ x`, `L' ↦ x'` |
| `cdSSShtuka` | the Čerednik–Drinfeld shtuka on the supersingular genus: `cdInfMod`, the moduli `ofGenus (ssGenus q' κ N …)`, class map `L ↦ e c₀`, `L' ↦ e (τ₀ c₀)`, `Φ` = `frobOnPlacesGeomLevel`, `pt` = the inclusion of the places |
| **`cd_ss_shtuka`** | **the wiring**: on the Čerednik–Drinfeld data at `q'` and level `N`, with `R = span ℤ v` and a global `γ` (`nrd γ = q'`, `γR` the prime above `q'`), the real lattices of `R`, `γR` at scale `1/q'` with the supersingular genus and the geometric Frobenius form an `AbsShtukaInfPt` with leg `q'` (`τ₀` = the class-set shift by `diag γ`, `c₀` = the class of `1`) |
| **`cd_ss_shtuka_ramanujan`** | at level one over the residue field of a valuation ring of `ℚ̄` over `q'`, that shtuka exists **and its moduli is Ramanujan at every `ℓ ≠ q'`** (`ramanujan_ssGenus`) |
| `conjByFiniteIdele_one`, `one_mem_finiteAdeleBox`, **`cd_ss_shtuka_ramanujan_maximal`** | level one for a maximal order (`m = 1`, `R = Λ₁`, `N = 1`): the eight Eichler-order hypotheses discharged (Tom: "Yes, start it"; `plans_2026-12-15/cd_data/`) |

**So.** The class-number-one primes supply `γ` unconditionally (`gamma_two` … `gamma_thirteen`) and the modification
(`cd_inf_two` … `cd_inf_thirteen`). Given the record's Čerednik–Drinfeld data, `cd_ss_shtuka` turns each into a shtuka
whose moduli is the supersingular genus, with Frobenius by definition and Ramanujan at every other prime. No Brandt matrix,
no (G), no class number and no `ℓ + 1` count is used.

**Open.**
- The Čerednik–Drinfeld data are hypotheses: the supersingular curve with endomorphism ring `Λ₁`, the matching `e` with
  its kernel-ideal condition, and `IsDefiniteRamifiedExactlyAt`, which has no proved instance.
- The FLT statements behind `ramanujan_ssGenus` are hypotheses, as in the record.
- The Frobenius equation is in point form. The Drinfeld–Lafforgue form `FrobeniusEquation` (`GlobalHolonomy` of the
  supersingular genus) is not built.
