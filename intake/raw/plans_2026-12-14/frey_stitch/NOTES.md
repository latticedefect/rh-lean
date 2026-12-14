# frey_stitch: the Frey curve between abc, Szpiro and the supersingular locus

Tom, 2026-12-14, relayed by the top session: "build the frey curve stitch too". The scope is to stitch abc ↔ Szpiro ↔ the
curves that the shtuka's supersingular places come from, through the Frey curve of `a + b = c`.

The Lean is in the tree at `Vendor/Whole/Dec14/FreyStitch/`, namespace `RH.FreyStitch`:
- `FreyStitch.lean`: 20 theorems;
- `Deuring.lean`: 13 theorems;
- `Conductor.lean`: 34 theorems.

All 67 are on the standard axioms (`Axioms.lean`, `axioms.out`). They are built on:
- the FLT tree's `FreyPackage.freyCurve`, `WeierstrassCurve.legendreCurve` and `WeierstrassCurve.hasseInvariant`
  (`Vendor/FLT/Definitions/`);
- `RH.AbcRow` (OpenAI's abc, `../abc_row/`).

## What the record had, read before writing

- **FLT tree.**
  - `FreyPackage` (`a, b, c, p` with `aᵖ + bᵖ = cᵖ`, `p ≥ 5`, `a ≡ 3 mod 4`, `b` even) and its `freyCurve`, the minimal
    model.
  - `freyGaloisRep`, the representation on `p`-torsion.
  - `ModularCurve.ssJSet` and `ssLocus`: supersingular as no `p`-torsion.
  - `ModularCurve.ssJSetHasse`: supersingular as Hasse invariant zero.
  - `legendreCurve`, `hasseInvariant`, and `exists_variableChange_eq_legendreCurve_of_isUnit_two`: every curve with
    `2` a unit is Legendre.
  - Nothing proves anything about the Hasse invariant of a given curve, or that the two notions of supersingular agree.
- **The shtuka.** `RH.GluedGenus.GlobalHolonomy` (`Definitions/Def_U64_GluedGenus.lean`): every Hecke eigensystem of the
  genus is the Frobenius traces of a continuous `ℓ`-adic representation of the absolute Galois group of `ℚ` (`HasGaloisRep`).
- **Alpöge.** `SzpiroConjecture` states Szpiro with explicit constants. Its conductor is his own Ogg/Tate-algorithm
  `conductor` (Kodaira types), and his `OverRationals` is the modified form on `max(|c₄|³, c₆², 1728|Δ|)`.

## Proved

| theorem | statement |
|---|---|
| `freyAB` | the Frey curve `E_{A,B} : y² = x(x − A)(x + B)`, over any commutative ring |
| `freyAB_Δ`, `freyAB_c₄` | `Δ = 16 (AB(A + B))²`, `c₄ = 16 (A² + AB + B²)` |
| `legendreCurve_eq_freyAB` | the FLT tree's Legendre curve is `E_{1, −t}` |
| `freyCurve_eq` | **the FLT tree's `freyCurve P` is `E_{aᵖ, bᵖ}`** after `x = 4x', y = 8y' + 4x'` |
| `freyCurve_Δ`, `freyCurve_c₄` | `Δ(freyCurve P) = (abc)^{2p} / 2⁸`, `c₄ = a^{2p} + aᵖbᵖ + b^{2p}` |
| `c₄_cube_bounds` | `1728 C⁶ ≤ |c₄(E_{A,B})|³ ≤ 4096 C⁶` for `C = A + B` |
| `abc_iff_freySzpiro` | **OpenAI's `Conjecture` ⇔ `FreySzpiro`**: `|c₄(E_{A,B})|³ ≤ K rad(ABC)^{6+ε}` for every `ε`, some `K` |
| `freySzpiro`, `freyDiscSzpiro` | both hold, since OpenAI's abc holds; the second is `|Δ(E_{A,B})| ≤ K rad(ABC)^{6+ε}` |
| `freyPackage_p_bounded` | with abc, the FLT tree's Frey packages exist only for `p` below some `N` |
| `hasse_freyAB` | **the FLT tree's `hasseInvariant q (E_{A,B}) = 4ᵐ Σ_{i ≤ m} C(m,i)² (−A)^{m−i} Bⁱ`**, `q` odd, `m = (q−1)/2` |
| `hasse_legendre` | for Legendre's curve, `(−4)ᵐ Σ C(m,i)² tⁱ`: the classical Deuring polynomial |
| `freyAB_hasse_eq_zero_iff` | mod an odd prime `ℓ`: Hasse invariant of the Frey curve `= 0` ⇔ `ℓ ∣ deuring ((ℓ−1)/2) A B` |

In `FreySzpiro`, the radical `rad(ABC)` stands where the conductor stands in Szpiro.

## Quick test (`scratch/deuring_check.py`, `.out`)

Eight Frey triples were checked at every prime `5 ≤ ℓ < 300` not dividing `2ABC`. The two tests compared are:
- `ℓ ∣ deuring`, the criterion proved above;
- `a_ℓ = 0` by point count, i.e. supersingular.

They agree at **474/474**. Supersingular primes found:

| triple | supersingular primes `< 300` |
|---|---|
| `1 + 8 = 9` | 7, 47, 191 |
| `2 + 3 = 5` | 7, 31, 71 |
| `3 + 125 = 128` and `5 + 27 = 32` | 11, 23, 47, 59, 71, 131, 167, 263 (the same list) |

This is a quick test, not a receipt.

## Deuring's side (`Deuring.lean`; Tom: "build the conductor and Deuring too")

| theorem | statement |
|---|---|
| `sum_pow_eq`, `sum_eval_eq_neg_coeff` | `Σ_{x∈𝔽_q} xⁱ = −1` when `0 < i` and `q−1 ∣ i`, else `0`; so for `deg g < 2(q−1)`, `Σ_x g(x) = −g_{q−1}` |
| `equation_iff_sq`, `natCard_y` | completing the square: points over `x` ↔ square roots of the two-torsion polynomial `f(x)` |
| `natCard_sqrts` | Euler's criterion as a count: `#{z : z² = c} = 1 + c^{(q−1)/2}` in `𝔽_q` |
| **`natCard_points`** | **`#W(𝔽_q) = 1 − hasseInvariant q W` in `𝔽_q`** for any elliptic curve, `q` odd |
| `noTorsion_of_hasse_eq_zero` | Hasse invariant zero ⇒ no `𝔽_q`-rational point of order `p` (`#W ≡ 1 mod p`, Lagrange) |
| **`ssJSetHasse_subset_ssJSet`** | **the FLT tree's `ssJSetHasse q K ⊆ ssJSet p K`** for every finite `K` of characteristic `p ≠ 2` |
| `freyAB_natCard` | `#E_{A,B}(𝔽_ℓ) = 1 − 4ᵐ deuring m A B` in `𝔽_ℓ` |
| **`freyAB_trace_dvd_iff`** | **`ℓ ∣ a_ℓ = ℓ + 1 − #E_{A,B}(𝔽_ℓ)` ⇔ `ℓ ∣ deuring`** |
| `freyAB_noTorsion_of_dvd_deuring` | then `E_{A,B}(𝔽_ℓ)` has no point of order `ℓ` |

So `freyAB_hasse_eq_zero_iff` now says when the Frey curve is supersingular in the trace sense (`ℓ ∣ a_ℓ`), and that
it then has no rational `ℓ`-torsion. The quick test above checks the trace criterion numerically.

## The conductor (`Conductor.lean`)

| theorem | statement |
|---|---|
| `dvd_b₂ … dvd_b₈`, `dvd_Δ`, `dvd_Δ_of_orders` | divisibility of `b₂, b₄, b₆, b₈, Δ` from the coefficient orders |
| **`componentCount_le`** | in every Tate form but `I₀`, Alpöge's `componentCount κ ≤ v(Δ_W)`: Ogg's exponent is at least `1` (ten Kodaira cases) |
| `norm_Δ_le` | two integral models, one with `p ∤ c₄`: the other's `‖Δ‖` is no larger (`c₄' = u⁻⁴c₄`, `Δ' = u⁻¹²Δ`) |
| `conductorExponent_eq_one` | a model with `p ∣ Δ` and `p ∤ c₄`: Alpöge's `conductorExponent = 1` |
| `conductorExponent_eq_zero` | a model with `p ∤ Δ`: `conductorExponent = 0` |
| `freyCurveInt_baseChange` | `freyCurveInt P` over `ℚ` is `freyCurve P` (`4 ∣ bᵖ − 1 − aᵖ`, `16 ∣ aᵖbᵖ`) |
| `freyCurveInt_Δ`, `freyCurveInt_c₄` | `2⁸ Δ = (abc)^{2p}`, `c₄ = a^{2p} + aᵖbᵖ + b^{2p}` in `ℤ` |
| `dvd_freyΔ_iff`, `not_dvd_freyc₄` | `ℓ ∣ Δ ⇔ ℓ ∣ abc` (at `2`, `2p ≥ 10 > 8`), and then `ℓ ∤ c₄`: semistable |
| `conductorExponent_frey` | exponent `1` at `ℓ ∣ abc`, `0` elsewhere |
| **`conductor_freyCurve`** | **Alpöge's `conductor (freyCurve P) = rad(abc)`** |
| `isGloballyMinimal_frey` | `freyCurveInt P` is globally minimal in Alpöge's sense (`c₄`, `Δ` coprime) |
| **`szpiro_frey_of_overRationals`** | **Alpöge's `OverRationals` on the Frey curve: `max(|c₄|³, c₆², 1728|Δ|) ≤ B¹²`, `B = sizeRoot(1/(n+6), integerConstant (n+5), rad(abc))`** |
| `exists_pos_triple` | a signed coprime `A + B = C` reorders to a positive coprime triple with `xyz = |ABC|` |
| **`freyPackage_szpiro`** | **Szpiro with the true conductor: `|Δ(freyCurveInt P)| ≤ K · conductor(freyCurve P)^{6+ε}`, from OpenAI's abc** |

`FreyPackage` is the FLT tree's hypothetical solution of `aᵖ + bᵖ = cᵖ`. Wiles's theorem says none exists; it is not in
Lean here. So the Frey-package statements are about the argument's shape. The general lemmas apply to every curve:
- `componentCount_le`, `norm_Δ_le` and the two exponent lemmas;
- `natCard_points` and `ssJSetHasse_subset_ssJSet`.

## Only stated (hypotheses in the record)

- Alpöge's `SzpiroConjecture.OverRationals`. `szpiro_frey_of_overRationals` applies it to the Frey curve; nothing proves
  it.

## Still missing

- **Deuring, the converse.** Hasse invariant nonzero (ordinary) ⇒ a point of order `p` over some finite extension. With
  it, the equivalence holds over an algebraically closed field: `ssJSetHasse = ssJSet` there, i.e. supersingular as "no
  `p`-torsion over `𝔽̄_p`". It needs one of:
  - the Hasse invariant over extensions, `H_{qⁿ}(W) = N(H_q(W))`, after which `#W(𝔽_{q^{q−1}}) ≡ 0 mod p` and Cauchy's
    theorem give the point;
  - Frobenius eigenvalues, `#W(𝔽_{qⁿ}) = qⁿ + 1 − αⁿ − βⁿ`.

  Neither is in Mathlib or the tree.
- **`ssJSet` over a finite field is weaker than supersingular.** It asks for no `K`-rational `p`-torsion. The inclusion
  above is over finite `K`; over `𝔽̄_p` it needs the converse.
- **Szpiro with the true conductor for general Frey curves.** `E_{A,B}` for coprime `A + B = C` without the FLT
  normalisation (`a ≡ 3 mod 4`, `2 ∣ b`) has a different conductor exponent at 2. `FreySzpiro` keeps `rad(ABC)` there.
- **GlobalHolonomy.** The Frey curve's `ℓ`-adic representation as `HasGaloisRep 2`, its modularity, and Ribet's
  supersingular module (unchanged).
