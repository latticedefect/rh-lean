# ogg_shtuka — Ogg on the shtuka, in its genus and in its rings (2026-12-14)

Tom:
- "if we know what the leech lattice is and the monster group is that our rossetta stone"
- "Ogg to the shtuka"
- "we might need to use the generalizaiton past the brandt matrix it was a good guide but we have other more gernal
  methods now"
- "the rings"

**The Lean.** In the tree at `Vendor/Whole/Dec14/OggShtuka/`: `OggShtuka.lean` (12 theorems) and `OggRings.lean`
(Tom: "put the rings in lean"; 8 theorems), namespace `RH.OggShtuka`, all on the standard axioms (`Axioms.lean`,
`axioms.out`; `monsterOrder_eq` uses `propext` only).

**The receipts.**
- `compute/receipts/2026-12-14_ogg_shtuka`: the flip on the supersingular `j`, every prime `≤ 9999`.
- `compute/receipts/2026-12-14_ogg_rings`: the endomorphism rings, every prime `5 ≤ p ≤ 1200`.

## 1. The shtuka at its own prime (Lean, on the general genus, no Brandt matrix)

The shtuka is the gluing of the supersingular genus `RH.GluedGenus.ssGenus p K N …`. Its classes are the supersingular
places of the modular function field at level `N`, and its operator at the characteristic `p` is Frobenius on those
places (`heckeAt_ssGenus_self`). `RH.OggShtuka` reads that operator at every level `N`:

| Lean | statement |
|---|---|
| `Tp`, `Tp_eq` | `T_p := heckeAt (ssGenus p K N …) p`, as a matrix on the supersingular places (equal by `rfl`) |
| `Tp_apply` | `T_p(i, j) = 1` if Frobenius sends `i` to `j`, else `0` |
| `Tp_eq_one_iff` | `T_p = 1` exactly when Frobenius fixes every supersingular place (`FlipTrivial`) |
| `Tp_mulVec`, `flipOdd_iff` | with Frobenius the permutation `σ`, `(T_p v) i = v (σ i)`, so `T_p v = −v` iff `v (σ i) = −v i` |
| `flipOdd_eq_zero` | a trivial flip has no odd vector |
| `exists_flipOdd_iff` | with `σ` an involution, a nonzero odd vector exists exactly when the flip is not trivial |
| `Ogg` (node) | at level 1, over an algebraically closed `K` of characteristic `p`: `FlipTrivial ↔ p ∈ monsterPrimes` |
| `ogg_monster` | from the node: at a Monster prime `T_p = 1`, no odd vector |
| `ogg_not_monster`, `flipOdd_iff_not_monster` | from the node, `σ` an involution: a nonzero odd vector exactly off the Monster primes |
| `monsterOrder_eq`, `primeFactors_monsterOrder` | `|M| = 2⁴⁶·3²⁰·5⁹·7⁶·11²·13³·17·19·23·29·31·41·47·59·71`; its prime factors are `monsterPrimes` |

The node `Ogg` is classical: Ogg (1975), every supersingular `j` in `𝔽_p` iff `genus X₀(p)⁺ = 0`. Two inputs stay
hypotheses:
- **The node itself.** The record's `ssJSet` is defined by `p`-torsion. Certifying the supersingular set prime by prime
  from that definition is a project of its own.
- **Frobenius as an involution `σ` of the places.** Classically every supersingular `j` lies in `𝔽_{p²}`.

The record's `RH.MonsterFlip` computed the same flip at 23, 41 (trivial), 83 and 167 (not trivial) on Brandt data. Here
it is stated on the general genus instead, as Tom asked.

## 2. The rings (Lean, on the FLT tree's quaternion orders and endomorphism rings)

The rings are the objects of the FLT tree's Čerednik–Drinfeld theorem: maximal orders `Λ : Submodule ℤ ℍ[ℚ, a, b]`
(`IsMaximalOrder`) of the definite algebra ramified exactly at `p` (`IsDefiniteRamifiedExactlyAt a b p`), and a
supersingular curve's endomorphism ring `rationalEndSubring κ X`, matched with `Λ` by an injective ring map `θ`.

| Lean | statement |
|---|---|
| `ContainsSqrtNeg Λ p` | `∃ x ∈ Λ, x * x = −p` |
| `mul_self_eq_neg_natCast_iff`, `containsSqrtNeg_iff` | in `ℍ[ℚ, a, b]`, `x² = −p` iff `re x = 0` and `(x x̄).re = p`: a trace-zero element of reduced norm `p` (the receipt's test) |
| `EndHasSqrtNeg`, `endHasSqrtNeg_iff_containsSqrtNeg` | through `θ`, the curve's endomorphism ring has a square root of `−p` iff `Λ` does |
| `DeuringFrobenius` (node) | a supersingular curve has `j^p = j` iff its endomorphism ring contains a square root of `−p` (its Frobenius) |
| `OggRings` (node) | every maximal order of the definite algebra ramified at `p` contains `√−p` iff `p ∈ monsterPrimes` |
| `j_frob_iff_containsSqrtNeg` | from `DeuringFrobenius` and `θ`: `j(X) ∈ 𝔽_p` iff `Λ` contains `√−p` |
| `ogg_rings_monster`, `ogg_rings_not_monster` | from `OggRings`: at a Monster prime every maximal order contains `√−p`; off them one does not |
| `ogg_rings_curve` | both nodes: at a Monster prime every supersingular curve matched with a maximal order has `j ∈ 𝔽_p` |
| `flipTrivial_iff_rings` | `Ogg` and `OggRings`: the shtuka's flip at its own prime is trivial iff every maximal order contains `√−p` |

## 3. What the receipts measured (both POSITIVE)

**`ogg_shtuka`**, every prime `p ≤ 9999`:
- the flip is trivial (`n = f`) exactly at the 15 Monster primes;
- `n = genus X₀(p) + 1`;
- `(n − f)/2 = genus X₀(p)⁺`;
- for `p ≤ 600`, the Brandt matrix at `p` is the flip and `dim S₂^{w_p = +1} = (n − f)/2`;
- the root-number `−1` curves of prime conductor sit only off the Monster primes;
- the published Monster order factors with prime support `monsterPrimes`.

At 167 the odd sector is the golden pair of `RH.MonsterFlip`, two Fricke-even forms with forced central zeros.

**`ogg_rings`**, every prime `5 ≤ p ≤ 1200`: the number of endomorphism rings containing `√−p` is `f`, and all of them
contain it exactly at the Monster primes `≥ 5`. For `p ≤ 200`, the rings without `√−p` come in types of two curves, the
pairs `j, j^p`.

## 4. Open

- **The nodes.**
  - `Ogg`: the record's `ssJSet` is defined by `p`-torsion, so certifying the supersingular set needs that definition
    worked out prime by prime.
  - `OggRings`.
  - `DeuringFrobenius`: the factorisation of a degree-`p` endomorphism through Frobenius; no isogeny theory in the
    tree.
- **Frobenius as an involution of the supersingular places**: every supersingular `j` lies in `𝔽_{p²}`.
- **The flip and the rings meet only through the Monster list** (`flipTrivial_iff_rings`). A direct door needs the
  Deuring correspondence:
  - every supersingular place carries a curve with `θ` onto a maximal order;
  - every maximal order arises that way.

  The Čerednik–Drinfeld theorem in the tree assumes one such curve (`X₁`, `θ₁`) and matches the class set.
- **Level `N`.** The flip lemmas hold at every level (`Tp_eq_one_iff`, `exists_flipOdd_iff`). What the odd sector counts at
  level `N > 1` (the `p`-new forms of level `pN` with `w_p = +1`, through Ribet's character group) was not measured.

