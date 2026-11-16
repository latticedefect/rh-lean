# The discrete Hopf fibration `S³ → S⁷ → S⁴` on the roots of `E₈` (2026-11-16)

Tom: "ricci flow acting on the spectral gemoetry, pointlcliare and hopf filbratltion on fiber bundles being the prime at d4
s3 and d8 s7 seems to be intersing", then "Yes, test it" (whether `E₈`'s 240 roots split into 10 fibres of the 24 Hurwitz
units). One file, `HopfE8.lean`, namespace `RH.HopfE8`. Compile: `lake env lean intake/raw/plans_2026-11-16/hopf_e8/HopfE8.lean`
(output `HopfE8.out`: no errors, no warnings; every theorem on `[propext, Classical.choice, Quot.sound]`; the finite checks are
`decide +kernel`, about 30 s). Intake only: not built, not in the DAG. Verdict: **positive**.

## What is proved

Coordinates: a quaternion `q` is recorded by `2q ∈ ℤ⁴`; Hurwitz means the four integers have one parity.

| theorem | statement |
|---|---|
| `ham_even`, **`toQuat_hmul`** | for Hurwitz `x`, `y` the Hamilton product has even entries, and `hmul` is the product of `ℍ[ℚ]` (Mathlib's `Quaternion.re_mul`, …) |
| `units_spec` | the 24 units `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2` are distinct, Hurwitz, of norm 1, and closed under `hmul` |
| `roots_spec` | `roots` (the `(x, 0)`, `(0, x)` with `N(x) = 2`, and the unit pairs `(u, v)` with `N(u − v)` even) has 240 distinct vectors, each a Hurwitz pair with `N(a) + N(b) = 2` and `N(a − b)` even |
| `simpleM_gram`, `phi_dot` | eight of them, as the columns of `simpleM`, have Gram matrix `4 E₈` (Mathlib's `CartanMatrix.E₈`, Bourbaki order); `phi v = simpleM v` is an isometry `(ℤ⁸, E₈) → ℍ²` (scaled by 4) |
| `rootList_map_perm`, **`e8_roots_eq`** | the record's `RH.E8Hodge.rootList` maps onto `roots` one to one, so `phi '' {v ∣ vᵀ E₈ v = 2} = roots`: **the roots of `E₈` are the pairs of Hurwitz quaternions of total norm 2 congruent modulo the prime `(1 + i)` of `𝓗` over 2** |
| `act_act` | the diagonal right action `(a, b) · w = (a w, b w)` is an action (associativity of `ℍ`, through `toQuat_hmul`) |
| **`fibres_spec`** | ten representatives; each fibre `{r₀ · w}` has 24 distinct roots; the ten fibres together are the 240 roots; the Hopf map `(N(a) − N(b), 2 a b̄)` is constant on each fibre, and its ten values are `±2 eₖ`, `k = 0, …, 4` (stated times 4), the ten vertices of the cross-polytope on the 4-sphere of radius 2 |
| **`act_mem`** | the 24 units act on all 240 roots (from the fibres, `act_act` and the group of units) |

## Reading

- The fibres are the quaternionic Hopf fibration `S³ → S⁷ → ℍP¹ = S⁴` restricted to the roots: the circle-free, quaternion
  version of `S¹ → S³ → S²`. Each fibre is a copy of the 24-cell (the unit group of `𝓗` on `S³`); the base is the 4-sphere's
  cross-polytope. The two fibres `(x, 0)`, `(0, x)` sit over the poles `±2e₀`; the other eight are `(1, r)` with `r` in the
  quaternion group `Q₈ = {±1, ±i, ±j, ±k}`, the units `≡ 1` modulo the prime over 2 (the kernel of `𝓗^× → 𝔽₄^×`), over
  `±2eₖ`, `k = 1, …, 4`.
- "The prime at d4": the gluing condition `a ≡ b mod (1 + i)𝓗` is the prime of the Hurwitz order over 2, the order's only
  finite ramified prime. The same prime is the factor at 2 in the sealed four-dimensional counts: `RH.DLadder.Four.card_S_eq`
  (`#{Hurwitz quaternions of norm n} = 24 · σ(odd part of n)`) and `ZZ4_eq_zeta` (`ℤ⁴`: `8 ζ(s)(1 − 4^{1−s}) ζ(s − 1)`); the
  `E₈` count `ZE8_eq_zeta` (`240 · 2^{−s} ζ(s) ζ(s − 3)`) has no factor at 2. Here the step `d4 → d8` glues two copies of
  the d4 object along that prime, and the result has no factor at 2.
- The record's `D4Lines` (`RH.DimensionCollapse`) is about `ℤ⁴`, not the `D₄` root lattice; the 24 units of this file are
  `D₄`'s roots.
- Earlier record: the thesis's `Framework.Brandt.e8_ten_24cells` is `(240 : Nat) = 10 * 24 := by sage` (the arithmetic only;
  `dag/inventory/thesis_lean_framework.tsv`, `plans_2026-11-02/e8_hodge/MINE.md` E5); the thesis cites Castro Perelman's
  discrete `S¹⁵ → S⁸` with octonionic `S⁷` fibres (Barnes–Wall `4320 = 18 × 240`, Sage `57_castro_barneswall_leech`), the
  `d = 8` analogue one step up; `plans_2026-11-16/hawking_page/NOTES.md` leaves open whether the twist `S³ → S⁷` Tom means is
  this fibration or the fermion sign. `plans_2026-11-11/e8_4d/FourD.lean` has the 24-cell star and its moments.

## What is not proved

- No door applies these results; `dag/backlog.tsv` says `no route`. Nothing here bears on `widen_core_ge_three`.
- That the photon clip of `plans_2026-11-16/ricci_clip_horth/` (the Hopf-horizontal projector of the thesis, on the class
  space `ℂ^H`) is related to this fibration: the two "Hopf" structures are different (a complex circle fibration on the
  class space; a quaternionic one on `E₈`), and nothing here connects them.
- The octonionic description: the record's `RH.Connect.Octavians` (octavian ring, `ofQuat_mul`) is not used; right
  multiplication of octonions by a quaternion subalgebra is not an action (the Cayley–Dickson half is an anti-action), so the
  fibres are taken on `ℍ²`.
