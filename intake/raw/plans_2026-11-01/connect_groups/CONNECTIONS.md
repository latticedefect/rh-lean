# CONNECTIONS — finite groups / golden / E8 / Cayley–Dickson  ↔  Brandt, Galois images, Atkin–Lehner

2026-11-01. Folder `intake/raw/plans_2026-11-01/connect_groups/` (intake, not built). Lean v4.33.1 / Mathlib 0df444a; every file
compiled alone with `lake env lean`. No `sorry`, `axiom`, `native_decide`, `#eval`; `decide +kernel` only. Axiom lines
(`#print axioms`, from scratch copies, not left in files) are all `[propext, Classical.choice, Quot.sound]` (or a subset).
Tom: "167 is not the whole story but it shows us the map".

**Sources.** Per Tom's correction, the *thesis itself* and the newest OpenAI repo, not the rh-lean intake copies (which are
byte-identical to the thesis for the files compared: `FanoOctonion`, `G2AsOctonionAutomorphism`, `MagicSquareColumn`,
`E8H4GoldenFold`, `DetB167JordanSeam`, `GenusFormula`):

* `new-physics/thesis_final/lean/Framework/{Substrate/E8CoxeterExponents, Substrate/FanoOctonion, Substrate/MagicSquareColumn,
  Cascade/E8H4GoldenFold, Brandt/CoxeterFrobenius, OrbitPolynomials/QbCoreIdentities}.lean`
* `new-physics/thesis_final/16_riemann_hypothesis/external/sphere_eversion_s6_2026_09_12/SphereEversion/Global/OctonionicCrossProduct.lean`
  (+ `S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`)
* `new-physics/openai-math/lean/OAI/Bridge/{E8Exponents, FibonacciFrobenius}.lean` (Lean 4.34.1; its `golden_iff_h4` proof shape is
  re-proved at the pin in `OrderLadder.lean`)
* sealed here: `Vendor/Oct31/GaloisDickson_wave2` (`galoisImage_cases_Q_vendored`), `Vendor/Oct31/CMOrders`.

## What the thesis has for Cayley–Dickson / octonions in Lean (audit)

| file | what is actually proved | verdict |
|---|---|---|
| `Substrate/FanoOctonion.lean` | `168 = 8·3·7 = 24·7`, 7 points/lines (`sage`/numerals) | no algebra, no Fano plane built |
| `Substrate/MagicSquareColumn.lean` | `[52,78,133,248]`, `27→56→133→248`, `[1,2,4,8]`, `[24,48,120]`, `1+7+…+29 = 120` | numerals only (`decide`) |
| `Cascade/E8H4GoldenFold.lean` | `240/8 = 120/4 = 30`; `7·{1,11,19,29} ≡ {7,17,13,23} mod 30` | numerals only |
| `Substrate/G2AsOctonionAutomorphism`, `E8DecompositionF4G2` | `dim G₂ = 14`, `248 = 52+14+26·7` | numerals only |
| `SphereEversion/.../OctonionicCrossProduct.lean` (S⁶ eversion) | the 7D cross product from the seven oriented Fano triples; bilinear, alternating, `⟪x×y,x⟫ = 0`, **Lagrange identity** `‖x×y‖² = ‖x‖²‖y‖²−⟪x,y⟫²` | **the only real octonion algebra in the thesis Lean** (Lean 4.28, needs the SphereEversion library; not compilable at this pin) |
| `Confluence/CrystalFanoFlow*.lean` | a nowhere-zero flow lands in one Fano line = a quaternion subalgebra | combinatorial `F₂³` statement |
| Sage `78_octavians_and_the_fold`, `78b_octavian_ring_coxeter_fix`, `78c_…` | the octavian ring, Coxeter fix, fold | **Sage only, no Lean** |

`Octavians.lean` here supplies what was missing: it builds the octonion product on the thesis's own `cross` and proves the 240-unit
octavian ring and its Coxeter action (status below).

## Files, main theorems

| file | main theorems |
|---|---|
| `OrderLadder.lean` | `proj_order_three/four/five/six`, `sl2_pow_five_iff`, `exists_order_five_zmod_iff`, `golden_root_zmod_iff`, `golden_root_iff_mod_thirty`, `quat_golden_of_order_five`, `icosian5_pow_five`, `a5_image_golden`, `a5_image_golden_root`, `galoisImage_cases_Q_golden`, `E197_galois_cases`, `no_order_five_quaternion_Q`, `no_projective_order_five_quaternion_Q`, `omega0_rung_three`, `iB_rung_four`, `cm_orders_at_167`, `golden_hecke_projective` |
| `E8Arithmetic.lean` | `coxE8_isometry`, `coxE8_orderOf` (=30), `cyclotomic_thirty`, `coxE8_charpoly` (= Φ₃₀), `coxE8_eigenvalue_iff`, `e8Exponents_eq_units`, `e8Exponents_sum`, `goldE8_golden_conceptual`, `goldE8_selfAdjoint`, `h4_class_iff_five_dvd`, `cunningham_terminates`, `golden_roots_along_chain`, `fib_ranks_chain`, `mckay_marks` |
| `BrandtGolden.lean` | `frob167_comm`, `brandt_on_golden`, `goldBlock_golden`, `frob_minus_space`, `no_golden_root_167`, `CuspidalFrobAL` (hypothesis), `golden_in_AL_plus` |
| `BrandtCharpoly.lean` | `charpoly_factor_annihilates`, `trace_B`, `qb_evals`, `qb_deriv_evals` |
| `CoxeterFrobenius.lean` | `traces_first_ten`, `trace_59`, `points_167`, `coxeter_pair_products`, `e2_is_minus_points_167`, `ladder_first_ten` |
| `Octavians.lean` | `Oct.normSq_mul`, `Oct.alternative_left`, `Oct.not_assoc`, `ofQuat_mul`, `fano_pairs`, `product_on_lines`, `fano_aut_card`, `Omega_length/norm/integral/e8_distribution/quaternion_lines`, `simple_gram`, `coords_roundtrip`, `coxAct_mem`, `coxAct_orbits`, `lattice_ring` (compiles in ~2.5 min) |

## Connection points

Status vocabulary: **PROVED** (Lean, file named) · **CONDITIONAL** (Lean, hypothesis quoted) · **NUMERICAL** (true integer
identity, no mechanism) · **NUMEROLOGY** (a match with no known reason, or an over-reading) · **OPEN**.

### 1. Order-5 / golden  ↔  Galois-image cases (Dickson's A₅)

1. **The ladder.** For `x² = t x − d`, `x` non-scalar, `xⁿ` scalar, the normalised trace square `s = t²/d` is: `n=3: s=1`, `n=4: s=2`,
   `n=5: s²−3s+1=0` (`s = φ²` or `φ⁻²`), `n=6: s=3`. **PROVED** `OrderLadder.proj_order_three/four/five/six`, for any ring over a field,
   instantiated for `2×2` matrices (`gl2_projective_order_five`) and `ℍ[K,a,b]` (`quat_mul_self`). Dickson's `A₄, S₄, A₅` are the groups
   generated by the elements of these four types.
2. **Golden trace and its converse** (`GoldenFive.golden_trace_of_order_five` strengthened to an iff): `det A = 1 ⇒ (A⁵ = 1 ↔ t²+t−1 = 0 ∨ A = 1)`.
   **PROVED** `sl2_pow_five_iff`.
3. **`SL₂(𝔽_ℓ)` has an element of order 5 iff `ℓ = 5 ∨ 5 ∣ ℓ²−1`** — exactly the side condition in the A₅ clause of the sealed `galoisImage_cases`.
   **PROVED** `exists_order_five_zmod_iff` / `golden_root_zmod_iff`. So the golden polynomial has a root in `𝔽_ℓ` precisely when Dickson's A₅ is available.
4. **Wiring into the sealed theorem.** An `A₅` special projective image has an element `σ` of determinant 1 with `tr⁴ − 3tr² + 1 = 0` and the golden
   polynomial has a root in `𝔽_ℓ`: **PROVED** `a5_image_golden`, `a5_image_golden_root`, and the composite
   `galoisImage_cases_Q_golden` (Dickson trichotomy for `Gal(ℚ̄/ℚ)` on `E[ℓ]` with a golden witness in the A₅ branch), instantiated at the thesis's
   electron curve `E₁₉₇` (`Δ = 197`): `E197_galois_cases`. It re-derives the sealed `5 ∣ ℓ²−1` clause from the A₅ clause alone and adds the witness; it
   does not strengthen the sealed theorem's truth.
5. **What `golden_trace_of_order_five` says about Frobenius traces there.** `σ` with `det ρ(σ) = 1` are those fixing `ζ_ℓ` (Frobenius at `p ≡ 1 mod ℓ`). If its projective
   image has order 5 then `a_p⁴ − 3p a_p² + p² ≡ 0 (ℓ)`. **PROVED as a statement about matrices** (`gl2_projective_order_five`). The identification "`ρ(Frob_p)` has trace `a_p`" is not
   wired (FLT's `Def_EllipticCurve_FrobeniusTrace` / `Def_HeckeGalois_EichlerShimura` would be the source): **OPEN link**, hypothesis in Lean form:
   `∀ p ≠ ℓ, ρ(Frob_p).trace = a_p ∧ ρ(Frob_p).det = p`.
6. **The golden Brandt sector is *not* an A₅ Frobenius.** If `λ² + λ − 1 = 0` is the `T_p` eigenvalue, `λ⁴ − 3pλ² + p² = (p−1)(3λ + p − 2)`
   (**PROVED** `golden_hecke_projective`): Frobenius of the golden eigenform has projective order 5 only if `3λ = 2 − p`; for `p = 2` only when `3 = 0`. Same polynomial `X²+X−1`,
   different roles: in `GoldenFive.order_five_golden` the polynomial is the *trace* of an order-5 group element and the *Hecke eigenvalue* of the golden sector, and nothing forces these to coincide.
   The common cause is only `√5 ∈ 𝔽_ℓ` (item 3). **Status: the shared polynomial is a coincidence of shape, not a Galois-image statement** — say so plainly.
7. **Order 5 never occurs over ℚ.** No norm-one element of order 5 in any `ℍ[ℚ,a,b]` and no projective order 5 (`no_order_five_quaternion_Q`, `no_projective_order_five_quaternion_Q`:
   `5` is not a rational square). **PROVED.** Consequently the golden operator on the Brandt module lives in the Hecke algebra (coefficients in `ℚ(√5)`) and not in the automorphism groups
   of supersingular curves; order 5 needs the icosians over `ℚ(√5)` (`OrderLadder.icosian5_pow_five`: an explicit unit icosian of order 5 in `ℍ[ℝ]`, **PROVED**).
8. **Characteristic 0 ladder on E₁₉₇.** Among the first ten primes, `a_p² ∈ {0,p,2p,3p}` exactly at `p = 2,3,5` (supersingular) and `a⁴−3pa²+p² ≠ 0` always.
   **PROVED** `CoxeterFrobenius.ladder_first_ten` (traces recomputed by kernel point counts, `traces_first_ten`).

### 2. E8 Coxeter element (h = 30) and exponents  ↔  primes mod 30, the chain 41 → 83 → 167, the Brandt golden sector

1. `coxE8` is an isometry of the E₈ Cartan matrix, has order exactly 30, and **its characteristic polynomial is the cyclotomic polynomial Φ₃₀** (via Φ₃₀(C)=0, irreducibility over ℚ,
   dimension count). Hence eigenvalues `ζ^m`, `m` coprime to 30: **E8 exponents = units mod 30**, `φ(30) = 8`. **PROVED** `coxE8_orderOf`, `coxE8_charpoly`, `coxE8_eigenvalue_iff`, `e8Exponents_eq_units`.
   `Σ exponents = 120 = 8·30/2` = #positive roots. **PROVED** `e8Exponents_sum`.
2. `goldE8 = C⁶ + C⁻⁶` satisfies `X²+X−1` because `C⁶` has order 5 and Φ₅(C⁶)=0 (conceptual proof `golden_of_cyclotomic_five`), and is self-adjoint for the E₈ form. **PROVED.**
3. **Golden primes = A₅-clause primes = H₄ exponent classes.** For a prime `ℓ > 5`: golden root exists mod ℓ ⇔ `5 ∣ ℓ²−1` ⇔ `ℓ mod 30 ∈ {1,11,19,29}`. **PROVED** `golden_root_iff_mod_thirty`, `h4_class_iff_five_dvd`
   (OAI's `golden_iff_h4` re-proved at the pin). This is a quadratic-reciprocity fact about 5 and the units mod 30; the identification of `{1,11,19,29}` with the *H₄* exponents is the thesis's classical Lie-theory input (not formalised here).
4. **The chain 41 → 83 → 167.** Residues mod 30: `11, 23, 17`; the golden polynomial has a root mod 41 only (`golden_roots_along_chain`, kernel), 167 is inert in ℚ(√5) (`BrandtGolden.no_golden_root_167`), and
   `167 ∣ F(168)` with exact rank `168` (`fib_ranks_chain`; OAI `FibonacciFrobenius.level167`). **PROVED** (finite facts).
   The chain cannot be extended: `p ≡ 11 mod 30 ⇒ 5 ∣ 8p+7` (`cunningham_terminates`, `2·167+1 = 335 = 5·67`). **PROVED, and it is the arithmetic of 30 = 2·3·5, i.e. of the prime 5 — not of E₈.**
5. **Brandt golden sector as the Frobenius / Atkin–Lehner minus space.** `B = B₂(167)` acts on `g₁ = e₄−e₆`, `g₂ = e₇−e₈` by `[[0,−1],[−1,−1]]` (`brandt_on_golden`), `A²+A−1 = 0`, `det A = −1`
   (so `T₂` is a unit of ℤ[φ] on that sector); **the −1 eigenspace of the swap `(4 6)(7 8)` is exactly `span(g₁,g₂)`** (`frob_minus_space`). **PROVED.**
   **CONDITIONAL** on the Atkin–Lehner statement, quoted:
   ```lean
   def CuspidalFrobAL (W : (Fin 15 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ)) : Prop :=
     ∀ v, massDot v = 0 → W v = - swapVec v        -- w₁₆₇ = −Frob on the cuspidal part
   ```
   then `golden_in_AL_plus`: the golden span is in `w = +1` (genus of `X₀(167)⁺ = 2`, Hecke field ℚ(√5); sign of the functional equation `−w`, external theory, not proved).
   The sealed `cmfrob`/`LevelInvolution` units are the intended source of `CuspidalFrobAL`; instantiating them at level 167 is **OPEN**.
6. **Same 2×2 matrix on both sides (honest reading).** `[[0,−1],[−1,−1]]` is `B₂(167)|_golden` and also the golden-plane action in `RHClose.E8TwoGoldenPlanes`. Any `ℤ[φ]`-cyclic module gives it; the content is
   "both are modules over `ℤ[X]/(X²+X−1)`", not an identity of lattices. **NUMERICAL.**
7. **Thesis's factorisation `charpoly B₂(167) = (T−3)(T²+T−1)Q_b`.** Kernel: `p(B) = 0` and `tr B = 4` (`charpoly_factor_annihilates`, `trace_B`); equality with the charpoly is Sage-verified in the thesis (needs charpoly machinery). **PROVED (annihilation).**
   `Q_b'(0) = 120 = Σ E₈ exponents`, `Q_b(2) = 13`, `Q_b(0) = 9`, `Q_b'(1) = 54 = 2·27`: **NUMEROLOGY** (true integers, no mechanism; one coefficient among thirteen matching a small framework integer is unsurprising).
8. **Pair products of E₁₉₇ traces over `(m, 30−m)` = `[7, 9, −12, 16]`, `e₂ = −156 = −#E(𝔽₁₆₇)`, `e₃ = −1728`.** Traces recomputed (`traces_first_ten`, `points_167`); `coxeter_pair_products`,
   `e2_is_minus_points_167`. **PROVED as integer facts; the readings are NUMEROLOGY** (no representation-theoretic reason for `Π_{pairs}` of Frobenius traces to be meaningful is given).
9. **McKay.** Affine `D̃₄, Ẽ₆, Ẽ₇, Ẽ₈` Cartan matrices kill their mark vectors and `Σ marks² = 8, 24, 48, 120`. **PROVED** `mckay_marks`; the identification with irreps of `Q₈, 2T, 2O, 2I` is McKay's theorem (cited).
   `|2I| = 120 = Σ E₈ exponents` (`mckay_120_is_exponent_sum`): true because both equal the number of E₈ positive roots / Σ of squares of marks — **explained, classical**.

### 3. Cayley–Dickson / octonions  ↔  GoldenFive, E8, quaternion orders in Vendor/FLT

1. The octonion product built from the thesis's `cross`: multiplicative norm over any commutative ring (8-square identity), alternative, **not** associative; the quaternion line `{x₁,x₂,x₃}` is Mathlib's `ℍ[R]` (`ofQuat_mul`),
   i.e. `ℍ[ℚ,−1,−1]`, the algebra of Vendor/FLT's `ℍ[ℚ,a,b]` at `a = b = −1`.
2. The Fano plane read off the product (7 lines, every pair on one line), `|Aut| = 168 = |PSL₂(𝔽₇)|`. `PSL₂(𝔽₇)` is a Dickson group; **`60 ∤ 168` ⇔ `5 ∤ 7²−1 = 48`**, so the Fano automorphism group does not contain A₅: consistent
   with item 1.3 (7 is inert in ℚ(√5), `7 mod 30 ∈ 7·H₄`). The identification `Aut(Fano) ≅ PSL₂(𝔽₇)` is classical and not formalised.
3. 240 unit octavians `Ω` (found by closing `±eₖ` and `½(1+x₁+x₂+x₄)` under the thesis product): all of norm 1, integral pairings, and for every `u` the pairing
   distribution `1, 56, 126, 56, 1` (the E₈ root system) — **PROVED** `Omega_norm`, `Omega_integral`, `Omega_e8_distribution`. Three of the seven Fano lines carry 24 units (Hurwitz units, `2T`;
   `1/24` = Eichler mass `(2−1)/24` at `p = 2`), four carry 8 (`Q₈`) — **PROVED** `Omega_quaternion_lines`. Simple roots `b₀..b₇ ∈ Ω` with Gram matrix `2·cartanE8`, and every element of `Ω` is an integral
   combination of them — **PROVED** `simple_gram`, `coords_roundtrip`. The ℤ-span `L` of the simple roots is a ring (`lattice_ring`: all 64 products of simple roots land in `L`) — **PROVED**.
   **The E₈ Coxeter element `coxE8` maps `Ω` to itself (`coxAct_mem`) and every orbit has size exactly 30** (`coxAct_orbits`, stated on simple-root coordinate vectors; `coords` is injective on `Ω` by
   `coords_roundtrip`) — **PROVED**; 8 orbits of 30. **NOT proved in Lean: closure `Ω·Ω ⊆ Ω` of all 57 600 products** — checked in Python (scratch, not in the repo) and the kernel check exceeds the heartbeat limit; and that
   `Ω` is *all* norm-1 vectors of `L` (minimal-vector enumeration). Status: **verified outside Lean / OPEN in Lean**.
4. Quaternion orders of Vendor/FLT: `CMOrders` gives `ω` (order 3, trd −1) in `Λ₀(m)` and `i` (order 4, trd 0) in `Λ₁(m)`; with the ladder these are the A₄ and S₄ rungs; at `p = 167 = 3·55+2 = 4·41+3` both orders exist (`cm_orders_at_167`).
   The Brandt weights `3 = 12/4` (j = 1728) and `2 = 12/6` (j = 0) in `mass167` match unit-group orders 4 and 6 — **NUMERICAL consistency; not proved** (needs `|Λ^×|` for the maximal orders, i.e. finiteness enumeration of norm-1 elements: OPEN).
   The A₅ rung is absent from every `ℍ[ℚ,a,b]` (1.7); it appears as the icosians over ℚ(√5), whose E₈-lattice incarnation (E₈ ≅ icosian ring under the trace form, `E8 → H4 ⊕ φH4`) is **not** proved here
   (`intake/.../golden_icosian/GoldenSplit.lean` has pieces). OPEN: a Lean `ℤ[φ]`-module structure on `Ω` via `goldE8`, matching the 120 unit icosians.

## Numerology, stated plainly

* `Σ exponents = 120 = |2I| = Q_b'(0)`: the first equality is a theorem (McKay / `rank·h/2`), the second is an equality of integers with no mechanism.
* `7 = Fano frustration = multiplier of the Galois swap 7·H₄ mod 30`: `7` is simply a generator of the non-H₄ coset of `(ℤ/30)ˣ`, and the order-168 Fano group is `PSL₂(𝔽₇)`; no causal link to `α⁻¹ = 144−7` is formalised (the thesis flags it "not yet claimed causal").
* `41, 83, 167` as "the map": a Cunningham chain of length 3, forced to stop by `5 ∣ 8p+7`. 41 golden, 83 and 167 inert. The genus sequence `0, 1, 2` of `X₀(p)⁺` is the thesis's computation, not re-proved here.
* Sharing the polynomial `X²+X−1` between an order-5 trace, `C⁶+C⁻⁶` on E₈ and `B₂(167)|_golden` is shared algebraic shape (`ℤ[φ]`), not a mechanism relating Frobenius images to Hecke eigenvalues (item 1.6).

## Remaining hypotheses, in Lean form

```lean
-- (a) Frobenius ↔ Hecke: needs FLT's Frobenius-trace / Eichler–Shimura statements
∀ p ≠ ℓ, (ρ (Frob p)).trace = a p ∧ (ρ (Frob p)).det = (p : ZMod ℓ)
-- (b) Atkin–Lehner = −Frobenius on the cuspidal Brandt module at 167 (BrandtGolden.lean)
def CuspidalFrobAL (W : (Fin 15 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ)) : Prop := ∀ v, massDot v = 0 → W v = - swapVec v
-- (c) mass weights = 12 / unit-group order of the maximal orders at j = 0, 1728
-- (d) charpoly equality (Sage-verified): (brandt167.map (Int.castRingHom ℤ)).charpoly = (X - 3) * (X^2 + X - 1) * Qb
-- (e) E8 ≅ icosians as Z[φ]-lattices; 240 = 120 + 120 under goldE8 (E8 → H4 ⊕ φH4)
```
