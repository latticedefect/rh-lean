# frey_stitch: the Frey curve between abc, Szpiro and the supersingular locus

Tom, 2026-12-14, relayed by the top session: "build the frey curve stitch too". The scope is to stitch abc ↔ Szpiro ↔ the
curves that the shtuka's supersingular places come from, through the Frey curve of `a + b = c`.

The Lean is in the tree at `Vendor/Whole/Dec14/FreyStitch/`, namespace `RH.FreyStitch`:
- `FreyStitch.lean`: 20 theorems;
- `Deuring.lean`: 13 theorems;
- `Conductor.lean`: 34 theorems;
- `FreyModularity.lean`: 11 theorems;
- `LevelTwo.lean`: 6 theorems;
- `TateModule.lean`: 11 theorems;
- `FrobeniusTrace.lean`: 18 theorems;
- `SpinCircle.lean`: 17 theorems;
- `LAdicTrace.lean`: 12 theorems.

All 142 are on the standard axioms (`Axioms.lean`, `axioms.out`). They are built on:
- the FLT tree's `FreyPackage.freyCurve`, `WeierstrassCurve.legendreCurve` and `WeierstrassCurve.hasseInvariant`
  (`Vendor/FLT/Definitions/`);
- `RH.AbcRow` (OpenAI's abc, `../abc_row/`);
- P2M's `WeilConjectures.hasse_elliptic_curve` (`Vendor/P2M`) and `RH.LucasDiophantine`;
- `WeilPos.frobenius_charPoly` (`Vendor/Whole/Nov07/WeilPositivity/HasseElliptic.lean`).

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

## The Galois side, modularity and Ribet (`FreyModularity.lean`; Tom: "and the GlobalHolonomy galois rep too", "and modularity and Ribet too")

**What the record and the ports have, read first:**

- **FLT tree, modularity** (`Def_FLTPrelim_Modularity`):
  - `CuspForm.IsNormalizedEigenform` on `CuspForm (Γ₀ N) 2`;
  - `apOfModel W p = p + 1 − #W(𝔽_p)`, `IsSemistableModel`;
  - `IsModularModelOfLevel W N`: an eigenform with `a_p(f) = a_p(W)` at good `p ∤ N`.
- **FLT tree, Galois representations:**
  - `Def_GaloisRep_Residual`: `ResidualGaloisRep`, `IsAttachedTo` (characteristic polynomial at Frobenius),
    `IsIrreducible`, `residualGaloisRepOf`;
  - `Def_GaloisRep_Adic`: `GaloisRepAdic`;
  - `freyGaloisRep`, on `p`-torsion.

  There is no Tate module, no trace formula and no modularity theorem.
- **Mathlib.** The level-one dimension formula (`CuspForm.rank_eq_zero_of_weight_lt_twelve`), nothing at `Γ₀(2)`.
- **GRH port** (`Ports/GrhCompact`):
  - `Lib/GaloisRep/Pseudocharacter/SemisimpleReps.exists_rep_of_trace` is linear algebra. It needs a monoid map
    `G →* ∏ M_{dᵢ}(k)` already in hand, and returns a representation with a given trace functional.
  - `Lib/GaloisRep/Main/SeedRepresentation.exists_rep_of_cuspidal_type` gives `ℓ`-adic representations of `Gal(Ē/E)`
    for odd-rank cuspidal forms on definite unitary groups over a CM field `E`.
  - Neither yields a representation of `Gal(ℚ̄/ℚ)` attached to a weight-2 form of `GL₂/ℚ` or to an elliptic curve. That
    would need base change to `E`, descent to `U(2)`, and an extension back to `ℚ`, none of which is in the port.
  - So `HasGaloisRep 2` does not ride on them. Neither does the genus's own representation (the open core of
    MassCongruence / DeligneDelta), which would need a transfer from the lattice genus to unitary groups.

**Proved:**

| theorem | statement |
|---|---|
| `reductionMod_freyAB`, `apOfModel_freyAB` | in the FLT tree's terms, `a_p(E_{A,B}) = p + 1 − #E_{A,B}(𝔽_p)` |
| **`apOfModel_freyAB_dvd_iff`** | **`p ∣ a_p ⇔ p ∣ deuring ((p−1)/2) A B`** at odd good `p` |
| `freyGaloisRep_supersingular` | given `FreyHasGaloisRep`, the trace of Frobenius at `p` is `a_p`, and `p` divides it exactly at Deuring's primes |
| `padicValNat_freyΔ` | `v_q(Δ) + v_q(2⁸) = 2p·v_q(abc)` |
| **`p_dvd_padicValNat_freyΔ`** | **Frey–Hellegouarch: `p ∣ v_q(Δ)` at every odd `q`** |
| `not_p_dvd_padicValNat_two_freyΔ` | `p ∤ v_2(Δ)`, since `v_2(Δ) + 8 = 2p·v_2(abc)` and `p ∤ 8` |
| **`serreLevel_frey`** | **Serre's level `∏_{q ∣ Δ, p ∤ v_q(Δ)} q` of the Frey curve is `2`** |
| `isSemistableModel_frey`, `fullRationalTwoTorsion_frey` | semistable in the FLT tree's sense; two-torsion roots `0`, `aᵖ/4`, `−bᵖ/4` |
| **`no_freyPackage`** | **`SemistableModularity`, `MazurRibet` and `NoLevelTwo` ⇒ no Frey package** |

**Stated, not proved (Props in the tree, each a published theorem):**

- `FreyHasGaloisRep A B`: GlobalHolonomy's `HasGaloisRep 2` with traces `a_p(E_{A,B})`. Classically the Tate module.
- `SemistableModularity`: a semistable integral model with `Δ ≠ 0` is modular of level `rad(Δ)` (Wiles; Taylor–Wiles).
- `MazurRibet`: a modular, semistable, globally minimal `W` with full rational `2`-torsion, and `p ≥ 5`, has a
  normalized weight-2 eigenform of level `serreLevel W p`. This combines Serre's Prop. 6 (irreducible by Mazur) with
  Ribet's level lowering.
- `NoLevelTwo`: no normalized weight-2 eigenform on `Γ₀(2)`, i.e. `S₂(Γ₀(2)) = 0`.

**Missing, exactly:**

- **The Tate module.**
  - `T_ℓ E = lim E[ℓⁿ]` is free of rank 2 over `ℤ_ℓ`. The FLT tree has `card_torsionBy_eq_sq_of_isAlgClosed` for each
    `n`.
  - Its Galois action is continuous.
  - It is unramified at good `p ∤ ℓ` (Néron–Ogg–Shafarevich).
  - Frobenius has characteristic polynomial `x² − a_p x + p`. This needs reduction injective on prime-to-`p` torsion,
    the Frobenius endomorphism, `deg(1 − φ) = #E(𝔽_p)`, and the Weil pairing for `det = p`.
  - None of this is in Mathlib or the tree.
- **`S₂(Γ₀(2)) = 0`.** Mathlib has `S_k(SL₂ℤ) = 0` for `k < 12`. The missing step is the norm `∏_{γ ∈ Γ₀(2)∖SL₂ℤ} f|γ`,
  a level-one cusp form of weight `6`, with holomorphy at the cusps for the slash translates.
- **Modularity and level lowering themselves.** These are a multi-year formalisation (Taylor–Wiles patching,
  `R = T`, Mazur's isogeny theorem, Ribet). The port's `Lib/LocalGL/TaylorWiles` and `New/Patching` have Taylor–Wiles
  primes but no `R = T` or modularity-lifting theorem. `New/Selmer/RibetElement` is Ribet's method for Selmer groups
  (Dasgupta–Kakde–Silliman–Wang), not level lowering.

**The shtuka link.**

Ribet's level lowering runs through the supersingular points. For `N = Mq`, the character group of the torus of
`J₀(N)` over `𝔽_q` is the free module on the supersingular points of `X₀(M)` over `𝔽̄_q` (Deligne–Rapoport,
Grothendieck), with the Hecke action. Ribet's exact sequence compares it with the Shimura curve's (Čerednik–Drinfeld).

In the record:
- the Čerednik–Drinfeld identification of Frobenius on the supersingular places with the class-set Hecke matrix is
  there (the FLT tree's theorem, `RH.OggShtuka`);
- Deuring now marks those places: Hasse zero ⇒ `ssJSet` over finite fields, and `p ∣ a_p ⇔ p ∣ deuring` for Frey
  curves.

The character-group description, the component groups, and Ribet's exact sequence are not in Lean. So the link from the
Frey curve's eigensystem to the supersingular module is not proved. What is proved is the arithmetic on either side:
- the Serre level, and the valuations that let Ribet remove every odd prime;
- Deuring's criterion at the supersingular places.

## `S₂(Γ₀(2)) = 0` and the Tate module (`LevelTwo.lean`, `TateModule.lean`; Tom: "build the tate module and S2(Γ0(2)) = 0 too")

**`S₂(Γ₀(2)) = 0`, proved (`cuspForm_Gamma0_two_eq_zero`).**
- `cuspNorm`: the norm of a cusp form, as a level-one cusp form. This is Mathlib's `ModularForm.norm` with the cusp
  condition added: every translate of a cusp form vanishes at the cusps, after Mathlib's `CuspForm.trace`.
- `card_quot_Gamma0_two_le`: `Γ₀(2)` has at most three cosets in `SL₂(ℤ)`. For `γ = [[a, b], [c, d]]` one of `c`, `a`,
  `c − a` is even, and then `γ = g δ` with `g ∈ {1, S, TS}` and `δ ∈ Γ₀(2)` given explicitly.
- So the norm has weight at most `6 < 12` and vanishes, by Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`. Then
  `f = 0` by `ModularForm.norm_eq_zero_iff`.
- `noLevelTwo`: the stated input `NoLevelTwo` is now proved.
- **`no_freyPackage_of_modularity`: semistable modularity and Mazur–Ribet alone leave no Frey package.**

**The Tate module, built (`TateModule.lean`).** `tateModule W ℓ` is the sequences `(Pₙ)` with `ℓⁿPₙ = 0` and
`ℓPₙ₊₁ = Pₙ`, i.e. `lim E[ℓⁿ]`.

| theorem | statement |
|---|---|
| `instDistribMulActionTate`, `tate_smul_apply` | `Gal(K/F)` acts on `T_ℓ` pointwise, through the FLT tree's action on points |
| `tateProj`, `tateProj_smul` | the level maps `T_ℓ → E[ℓⁿ]`, Galois-equivariant |
| `tateProj_eq_zero_iff` | **`ker(T_ℓ → E[ℓⁿ]) = ℓⁿ T_ℓ`** |
| `tate_eq_zero_of_nsmul_eq_zero` | `T_ℓ` has no `ℓ`-torsion |
| `card_tateLevel` | `#E[ℓⁿ](K) = ℓ^{2n}`, `K` algebraically closed, `ℓ ≠ 0` (the FLT tree's `card_torsion_of_isAlgClosed`) |
| `tateMul_surjective` | `[ℓ] : E[ℓⁿ⁺¹] → E[ℓⁿ]` is onto (kernel `E[ℓ]` of order `ℓ²`, by counting) |
| **`tateProj_surjective`** | **every point of `E[ℓⁿ]` lifts to `T_ℓ`**, so `T_ℓ/ℓⁿT_ℓ ≅ E[ℓⁿ]`, of order `ℓ^{2n}` |
| `frey_tate` | for the FLT tree's Frey curve over `ℚ̄` and every `ℓ ≠ 0` |

**Still missing for `HasGaloisRep 2` (`FreyHasGaloisRep`):**

- **`T_ℓ ≅ ℤ_ℓ²` as a `ℤ_ℓ`-module.** The levels are each `(ℤ/ℓⁿ)²` (order `ℓ^{2n}`, killed by `ℓⁿ`, `E[ℓ]` of order
  `ℓ²`). What is missing is the `ℤ_ℓ`-action, through `PadicInt.toZModPow`, and a compatible choice of bases up the
  levels.
- **Continuity.** Each `E[ℓⁿ]` is fixed by the open subgroup of the finite extension its coordinates generate (the FLT
  tree's `GaloisFactorsThroughFiniteLevel` is that statement level by level). This gives the continuity
  `HasGaloisRep` asks for.
- **Unramified at good `p ∤ ℓ`** (Néron–Ogg–Shafarevich).
- **The trace of Frobenius.** `tr ρ(Frob_p) = a_p = p + 1 − #E(𝔽_p)` needs the reduction map injective on
  prime-to-`p` torsion, the Frobenius endomorphism `φ` on `E/𝔽_p`, `#E(𝔽_p) = deg(1 − φ)`, and the Weil pairing for
  `det = p`. This is the one deep piece. `natCard_points` (Deuring.lean) is the point-count side of it.

## Toward the trace of Frobenius (`FrobeniusTrace.lean`; Tom: "build the trace of frobenius too", "Build the partial pieces")

The full formula `tr ρ_ℓ(Frob_p) = a_p`, `det = p` is not built. It needs isogeny-degree theory in characteristic `p`:
- `1 − φ` maps `E(𝔽̄_p)` onto itself with kernel `E(𝔽_p)`;
- the degree of a separable isogeny equals the size of its kernel;
- duals add, so `φ + φ̂ = [a]`.

The FLT tree's dual-isogeny layer turns a dual pair into the characteristic polynomial (`DualEndData`,
`charPoly_of_dualIsogenyExistence`, `exists_isDualPair_of_sepFrobFactor`). Its degree theory is in characteristic 0
only. Proved here, the two pieces reachable without it:

| theorem | statement |
|---|---|
| `galois_trivial_two` | `Gal(ℚ̄/ℚ)` acts trivially on `E_{A,B}[2](ℚ̄) = {0, (0,0), (A,0), (−B,0)}` (FLT count `#E[2] = 4`) |
| `two_dvd_card_freyAB` | `(0, 0)` has order `2` mod `p`, so `#E_{A,B}(𝔽_p)` is even |
| **`freyAB_trace_mod_two`** | **the trace formula mod 2:** for every `σ` (a Frobenius at `p` included), the FLT tree's `galoisTrace` on `E[2]` is `a_p`, and its determinant is `p`, mod `2`, at every odd good `p` |
| `exists_algebraMap_eq_of_pow_eq` | in any field over `𝔽_p`, `x^p = x` ⇒ `x ∈ 𝔽_p` |
| **`exists_fixed_torsion_iff`** | **the `p`-power Frobenius of `k ⊇ 𝔽_p` fixes a nonzero `ℓ`-torsion point iff `ℓ ∣ #E(𝔽_p)`** |
| **`det_one_sub_frobenius_eq_zero_iff_charpoly`** | **`det(1 − ρ̄_ℓ(Frob)) = 0` in `𝔽_ℓ` iff `ℓ ∣ 1 − a_p + p`**, the value at `1` of `x² − a_p x + p` |
| `freyAB_det_one_sub_frobenius` | the same for the Frey curve, with the FLT tree's `apOfModel` |

So the characteristic polynomial of Frobenius on `E[ℓ]` and `x² − a_p x + p` agree, mod `ℓ`, on whether `1` is a root.
For the Frey curve they agree mod `2` entirely.

The quadratic relation `φ² − tφ + p = 0` was already in the record (`WeilPos.frobenius_charPoly`, with `t` the FLT
degree trace); `LAdicTrace.lean` below reads it on `E[n]`. What is still missing for `tr = a_p` is one input,
`#Fix(φ) = d(1 − φ)` (the separable degree of `1 − φ`).

**Missing for the Frey curve over `ℚ`:** identifying `Frob_p ∈ Gal(ℚ̄/ℚ)` on `E[ℓⁿ](ℚ̄)` with Frobenius on the reduction.
- The FLT tree has reduction onto the `ℓ`-torsion (`exists_reduceHom_eq_of_nsmul_eq_zero_of_natCast_ne_zero`), and both
  sides have `ℓ^{2n}` points.
- The decomposition-group equivariance of the reduction map is not assembled.

## The spin circle (`SpinCircle.lean`; Tom: "go", then "Port it first")

**The port.** P2M's `WeilConjectures.hasse_elliptic_curve` was not in the tree, because unit 31 left its closure out:
`Def_RiemannRoch_WeierstrassDedekind` and `Def_RiemannRoch_WeierstrassGenus` declare
`WeierstrassCurve.Affine.{yCoord, algebraMap_polynomial_injective, placeOfPoint, CoordinateRing.isDedekindDomain}` with
other types than the FLT tree's constants of the same names.
- `scripts/pipeline/vendor_p2m.py` now takes the closure, with a new rule RENAME: in every file that imports one of the two
  Definitions, the four identifiers carry the suffix `RR`.
- It writes 47 new files under `Vendor/P2M`:
  - 19 Definitions (the riemann-roch-function-fields development);
  - 14 Theorem/Solution pairs (`FunctionField.riemann_roch`, `WeierstrassCurve.Affine.genus_eq_one`, the four `Bridge`
    theorems, `hasse_elliptic_curve`).
- The other 1,589 files it writes are byte-equal to the tree.
- The scan of the 47 files finds no forbidden construct and no metaprogramming, only `set_option maxHeartbeats` lines.

**The statement.** For an elliptic `W` over a finite field `k` with `q` elements, there are `α, β = ᾱ` with
`|α| = |β| = √q` and `#W(𝔽_{qᵐ}) = 1 − αᵐ − βᵐ + qᵐ` for every `m ≥ 1`, where `𝔽_{qᵐ}` is Mathlib's
`FiniteField.Extension k p m`.

**Proved** (`RH.FreyStitch`):

| theorem | statement |
|---|---|
| `card_extension_one` | `#W(𝔽_{q¹}) = W.card`: P2M's level `1` is the FLT tree's count |
| **`spin_circle`** | **`|α| = √q`, `α + ᾱ = a` (the FLT tree's `traceOfFrobenius`), `αᾱ = q`, `#W(𝔽_{qᵐ}) = qᵐ + 1 − (αᵐ + ᾱᵐ)`** |
| `hasse_bound` | `a² ≤ 4q` |
| **`card_tower`** | **`#W(𝔽_{qᵐ}) = V_m(q + 1, q) − V_m(a, q)`**: the vacuum pair `(1, q)` minus the Frobenius pair, in the record's Lucas `V` |
| `card_tower_sq_le` | `(qᵐ + 1 − #W(𝔽_{qᵐ}))² ≤ 4qᵐ` at every level, from `lucas_norm` |
| `spin_angle` | `a = 2√q cos θ`, `#W(𝔽_{qᵐ}) = qᵐ + 1 − 2√qᵐ cos mθ`, from `lucasV_rotation` |
| **`card_tower_eq_norm`** | **`#W(𝔽_{qᵐ}) = N(1 − ωᵐ)`** for the Frobenius root `ω` of `X² − aX + q` in `QuadraticAlgebra ℤ (−q) a` |
| `frobenius_tower_mem_normSolutions` | `(V_m(a, q), (4q − a²) U_m²)` solves `s² + D = 4qᵐ`: the record's `frobenius_mem_normSolutions`, its hypothesis `a² ≤ 4q` supplied |
| `freyAB_spin_circle`, `freyAB_card_tower`, `freyAB_angle`, `freyAB_card_tower_eq_norm` | the same at the Frey curve mod `p`, with `q = p` and `a = a_p(E_{A,B})`, the FLT tree's `apOfModel` |
| **`freyAB_matter`** | **`a_p(E_{A,B})² < 4p` strictly** (`4p` is not a square), so `matter_norm` holds: `V_k² + (4p − a_p²) U_k² = 4pᵏ` |

**What it joins.** Three things now hold together, on one curve:
- P2M's function-field side: genus `1` and the Riemann hypothesis for curves;
- the FLT tree's `traceOfFrobenius` and `apOfModel`;
- the record's Lucas side: `lucasV_vacuum`, `lucasV_rotation`, `lucas_norm`, the Frobenius algebra `ℤ[ω]` and Eichler's
  index.

The `ℓ`-adic side is the next section.

## The trace of Frobenius on `E[n]` (`LAdicTrace.lean`; Tom: "build the l adic trace", "Yes, wire it")

**What the record had.** `WeilPos.frobenius_charPoly` (intake `plans_2026-11-07/weil_positivity/HasseElliptic.lean`,
moved into the tree at `Vendor/Whole/Nov07/WeilPositivity/` by another session): for an elliptic `W` over a finite field
with `q` elements and `k` algebraically closed, the `q`-power Frobenius `π` on `W(k)` satisfies `π² − tπ + q = 0`, with
`t = d(1 + π) − 1 − q` and `d` the FLT tree's characteristic-free `x`-degree. Searched before writing: P2M's
`Pic0.trace_pow_torsion_eq_of_pushforwardAlong` (intake fetch, proved; its 2,112-file closure is not compiled); the FLT
tree's Eichler–Shimura on `Pic⁰` (modular curve only) and its isogeny degrees (`CharZero` only).

**Proved** (`RH.FreyStitch`):

| theorem | statement |
|---|---|
| `sq_sub_trace_add_det` | Cayley–Hamilton in rank two: `f² − tr(f) f + det(f) = 0` |
| `trace_det_of_quadratic` | `f² − tf + q = 0` and a cyclic vector `v` (`v`, `f v` independent) give `tr f = t`, `det f = q` |
| `exists_linearIndependent_pair` | over a field, a non-scalar endomorphism in rank two has a cyclic vector |
| `frobenius_smul_eq` | the FLT tree's action of `frobeniusAlgEquivOfAlgebraic` on `W(k)` is `WeilPos.frobeniusPoint` |
| `frobenius_quadratic_torsion` | `π² − tπ + p = 0` on `E[n]`, as a `ℤ/n`-linear map (the FLT tree's `galoisRepModuleEnd`) |
| **`trace_det_frobenius_torsion`** | **with a cyclic vector on `E[n]`, `(n : k) ≠ 0`: the FLT tree's `galoisTrace` is `t` and the determinant is `p`, in `ℤ/n`** |
| `trace_det_frobenius_prime` | at a prime `ℓ ≠ p` where Frobenius on `E[ℓ]` is not scalar: trace `t`, det `p` in `𝔽_ℓ` |
| `natCard_fixed_frobeniusPoint` | `#{P ∈ W(k) | πP = P} = #W(𝔽_p)` |
| `frobeniusTrace_eq_traceOfFrobenius` | `#Fix(π) = d(1 − π)` ⇒ `t = p + 1 − #W(𝔽_p)`, the FLT tree's `traceOfFrobenius` |
| `freyAB_trace_det_torsion` | the Frey curve mod `p`: trace `t_p`, det `p` on `E_{A,B}[n]` |
| **`freyAB_galoisTrace_eq_apOfModel`** | **with the input `#Fix(π) = d(1 − π)`: `tr(Frob_p \| E_{A,B}[n]) = a_p(E_{A,B})` in `ℤ/n`** |

**Still missing:**
- `#Fix(π) = d(1 − π)`, the separable degree of `1 − π` in the FLT tree's `x`-degree;
- the scalar case: where Frobenius is a scalar on `E[n]` (for the Frey curve, `n = 2`), Cayley–Hamilton gives nothing;
  `freyAB_trace_mod_two` covers `n = 2` directly;
- `Frob_p ∈ Gal(ℚ̄/ℚ)` on `E_{A,B}[n](ℚ̄)` through reduction (the trace-of-Frobenius section above).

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

  The second is now in the tree (`spin_circle`, through P2M's `hasse_elliptic_curve`); the converse is not built on it.
- **`ssJSet` over a finite field is weaker than supersingular.** It asks for no `K`-rational `p`-torsion. The inclusion
  above is over finite `K`; over `𝔽̄_p` it needs the converse.
- **Szpiro with the true conductor for general Frey curves.** `E_{A,B}` for coprime `A + B = C` without the FLT
  normalisation (`a ≡ 3 mod 4`, `2 ∣ b`) has a different conductor exponent at 2. `FreySzpiro` keeps `rad(ABC)` there.
- **GlobalHolonomy, modularity, Ribet.** `NoLevelTwo` is proved (`LevelTwo.lean`). `FreyHasGaloisRep`,
  `SemistableModularity` and `MazurRibet` are stated, and the chain from the last two to "no Frey package" is proved.
  The Tate module is built up to the four items above.
