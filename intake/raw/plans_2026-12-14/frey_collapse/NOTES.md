# frey_collapse: the Frey curve collapses to a node at the primes of abc (2026-12-14)

Tom, 2026-12-14: "so it looks to me that frey curve on abc is like have the frobiense as dimensional collpase and then it
creates the galois oribits", "so its like a inversion twist", "Yes, build it". Standing instruction: put it all in the
tree. A correction relayed by the parent session during the build: the FLT tree's Tate curve and Mathlib's reduction
types and local polynomial exist and are to be used, not restated; that is done below.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/FreyCollapse/FreyCollapse.lean`, module
`Vendor.Whole.Dec14.FreyCollapse.FreyCollapse`, namespace `RH.FreyCollapse`. Not yet imported by `Vendor.lean` (a shared
file; the parent session adds it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.FreyCollapse.FreyCollapse`. `Axioms.lean` here prints the axioms of its 107 theorems and 5
of its definitions into `axioms.out`: 100 depend on `[propext, Classical.choice, Quot.sound]`, 12 on
`[propext, Quot.sound]`, nothing else; no `sorry`, no `native_decide`, no `axiom`.

Imports, all committed on `origin/main` with built `.olean`s: `RH.FreyStitch` (`FreyStitch.lean`, `Conductor.lean`,
`SpinCircle.lean`, which brings P2M's Hasse theorem and `RH.LucasDiophantine`), `RH.HorizonHecke`, `RH.KerrCFT` (which
brings `RH.BoostRotation`), and three of the FLT tree's Tate-curve theorems.

## Sources (file and line)

| what | where |
|---|---|
| the Frey curve `freyAB A B = ⟨0, B − A, 0, −AB, 0⟩`, `Δ = 16(AB(A+B))²`, `c₄ = 16(A² + AB + B²)` | `Vendor/Whole/Dec14/FreyStitch/FreyStitch.lean:32, 35, 41` |
| conductor exponent `1` from a model with `p ∣ Δ`, `p ∤ c₄`; `0` from `p ∤ Δ` (Alpöge's Ogg-formula definition) | `Vendor/Whole/Dec14/FreyStitch/Conductor.lean:233, 256` |
| `(freyAB A B).reductionMod p = freyAB (A mod p) (B mod p)`; `apOfModel = p + 1 − #Point` | `Vendor/Whole/Dec14/FreyStitch/FreyModularity.lean:37, 42` |
| the FLT tree's `card`, `traceOfFrobenius`, `apOfModel` | `Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean:70–78` |
| the spin circle, Hasse, the Frey curve as matter | `Vendor/Whole/Dec14/FreyStitch/SpinCircle.lean:209, 222, 265` |
| P2M's Hasse theorem `WeilConjectures.hasse_elliptic_curve` | `Vendor/P2M/Theorems/Thm_WeilConjectures_hasse_elliptic_curve.lean:11` |
| the vacuum's power sums `lucasV_vacuum`, `lucasV_eq_of_roots` | `Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean:250, 225` |
| `vacuum_eq` (`q + 1 = 2√q cosh η`) | `Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean:84` |
| `photon_temps` | `Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean:73` |
| `hecke_one`, `hecke_exchange` | `Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:210, 120` |
| Tate's `xfun w = w/(1 − w)²`, `yfun w = w²/(1 − w)³`, `xfun_inv` | `Vendor/FLT/Definitions/Def_TateCurve_PointSeries.lean:32, 34, 40` |
| `TateCurve.nodal_xfun_yfun`, `pointX_inv`, `pointY_inv` | `Vendor/FLT/Theorems/Thm_TateCurve_{nodal_xfun_yfun,pointX_inv,pointY_inv}.lean` |
| Mathlib: `IsMinimal`, `HasMultiplicativeReduction`, `HasSplitMultiplicativeReduction`, `reduction` | `.lake/packages/mathlib/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean:232, 303, 322, 274` |
| Mathlib: `localPolynomial` (`1 − aT + qT²`, `1 − T`, `1 + T`, `1`), `LFunction` | `.lake/packages/mathlib/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean:42, 77` |
| Mathlib: the group law on `Point` (no `IsElliptic` needed), `add_some`, `add_of_Y_eq`, `slope` | `.../EllipticCurve/Affine/Point.lean:661–782`, `.../Affine/Formula.lean:175` |
| Golay's twist `inv8` (field inversion on `𝔽₈`), `inv8_mul`, `inv8_inv8` | `Vendor/Whole/Dec14/Turyn/Turyn.lean:82, 86` (on `origin/main`; not imported, another build is active there) |
| Kronecker on the roots, `T_ℓ ≡ Fr + Ver` | `Vendor/Whole/Dec14/MixedEichlerShimura/KroneckerRoots.lean` (cited, not imported) |

## Theorem table (line numbers in `FreyCollapse.lean`)

| theorem | statement |
|---|---|
| `nodal_Δ`, `nodal_c₄`, `nodal_node`, `nodal_nonsingular_iff` | the standard node `y² = x²(x + c)`: `Δ = 0`, `c₄ = 16c²`; `(0, 0)` is singular and, for `c ≠ 0` in odd characteristic, every other point is smooth |
| `tEquiv` (146) | `P ↦ t = y/x` is a bijection from the smooth points (with `∞`) to `{∞} ∪ {t : t² ≠ c}`; inverse `x = t² − c`, `y = t(t² − c)` |
| `card_point` (171) | **`#E_ns(K) = |K| − χ(c)`**, `χ` the quadratic character, over any finite field of odd characteristic |
| `slope_param`, `param_add`, `param_add_neg`, `tOf_add` (309) | Mathlib's chord-tangent addition in the parameter: `t₁ ⋆ t₂ = (t₁t₂ + c)/(t₁ + t₂)`, `t ⋆ (−t) = ∞` |
| `tOf_neg` | `−P` is `t ↦ −t` |
| `cayley_tLaw`, `uOf_add` (407) | `u = (t − s)/(t + s)` (`c = s²`) turns the torus law into multiplication: `u(P + Q) = u(P)u(Q)` |
| `uOf_neg` (414) | **the inversion twist**: `u(−P) = u(P)⁻¹` |
| `uOf_injective`, `uOf_surjective`, `toUnits` (493) | **split: the smooth points form `Kˣ`**, an `AddEquiv` to `Additive Kˣ` for Mathlib's group law (the full group isomorphism) |
| `x_eq_of_uOf` (511) | on a smooth affine point `u ≠ 1` and `x = 4c/(u + u⁻¹ − 2)` |
| `nodalAt`, `variableChange_nodalAt`, `shift` (585) | the node at `(r, 0)`; `x = x' + r` takes it to the standard node; the translation is an `AddEquiv` of smooth points |
| `frey_roots` (640) | if `a, b` are not both `0` and `ab(a + b) = 0`, exactly two of `0, a, −b` coincide |
| `freyAB_eq_nodalAt`, `freyAB_variableChange` (741) | the Frey curve is the node at `(freyR, 0)`; `x = x' + freyR` gives `y² = x²(x + c)`, `c = freyC` |
| `freyC_ne_zero`, `freyC_sq`, `freyC_eq` (693) | `c ≠ 0`, `c² = a² + ab + b²`, and **`c = (b − a)(2a + b)(a + 2b)/(2(a² + ab + b²))`** (`= −c₆/(4c₄)`); casewise `c = b, −a, a` for `p ∣ A, B, C` |
| `freyAB_Δ_eq_zero`, `freyAB_c₄_ne_zero`, `freyAB_node` (723) | **the node**: `Δ = 0`, `c₄ ≠ 0`, `(freyR, 0)` is the one singular point |
| `card_freyAB` (746), `freyAB_split_units` (753) | `#E_ns = |K| − χ(c)`; split: Mathlib's group of smooth points of `E_{a,b}` is `≃+ Additive Kˣ` |
| `pow_card_pow_div_two`, `quadraticChar_map` (790) | `χ_{𝔽_{qⁿ}}(c) = χ_{𝔽_q}(c)ⁿ` for `c ∈ 𝔽_q` |
| `frobSign`, `frobSign_eq`, `frobSign_eq_one_iff` | `ε = (c/p) = ±1`; `ε = 1` iff `c` is a square mod `p` |
| `frey_node_mod_p` (865) | for `A, B` coprime and odd `p ∣ ABC`: all of the node facts mod `p` in one statement |
| `card_frey_mod_p` (883) | `#E_ns(𝔽_p) = p − ε` |
| `apOfModel_frey_bad` (890) | **the FLT tree's `apOfModel` at a prime of `abc` is `1 + ε`** (see below) |
| `ap_with_node_eq` (896) | counting the node, `p + 1 − #W(𝔽_p) = ε` |
| `card_frey_tower` (903) | `#E_ns(𝔽_{pᵐ}) = pᵐ − εᵐ` and, with the node, `pᵐ + 1 − #W = εᵐ`, on `FiniteField.Extension (ZMod p) p m`, the fields of the spin-circle tower |
| `frey_conductorExponent_bad` (939), `frey_conductorExponent_good` (1468) | Alpöge's conductor exponent of `E_{A,B}/ℚ_p` is `1` at odd `p ∣ ABC` (with `A, B, C ≠ 0`), `0` at odd `p ∤ ABC` |
| `tangentPoly`, `splits_quadratic_iff`, `splits_tangentPoly_iff` (1005) | Mathlib's split test polynomial `c₄T² + a₁c₄T − (54b₆ − 3b₂b₄ + a₂c₄)` has discriminant `−c₄c₆`; it splits iff `−c₄c₆` is a square (odd characteristic, `c₄ ≠ 0`) |
| `frey_neg_c₄_c₆`, `frey_splits_iff` | for the Frey node `−c₄c₆ = (32c²)²c`: split iff `c` is a square |
| `isMinimal_of_c₄` (1087) | over any DVR: an integral model with `c₄` a unit is Mathlib-`IsMinimal` |
| `frey_hasMultiplicativeReduction` (1131) | over any DVR with residue characteristic `≠ 2`: `E_{a,b}` with `ab(a + b) ≡ 0`, `a, b` not both `≡ 0`, is `HasMultiplicativeReduction` |
| `frey_split_iff` (1151) | `HasSplitMultiplicativeReduction` iff `c` is a square in the residue field |
| `frey_localPolynomial` (1169) | **Mathlib's `localPolynomial` of `E_{a,b}` is `1 − T` (split) or `1 + T` (non-split)**, through Mathlib's chosen `minimal` model (`|u| = 1`, so `c₄` stays a unit and `−c₄c₆` changes by a square) |
| `frey_padic` (1275) | over `ℚ_p`, `ℤ_p`, odd `p ∣ ABC`, `A, B` coprime, `A, B, C ≠ 0`: `HasMultiplicativeReduction`; split iff `ε = 1`; `localPolynomial = 1 − εT` |
| `toUnitsIn`, `torus_equiv` (1415), `freyAB_nonsplit_torus` (1450) | **non-split: the smooth points form the norm-one torus**: for `c` a non-square in `𝔽_q` and any `L ∋ s = √c`, the Cayley map is a group isomorphism onto `μ_{q+1}(L)` |
| `frey_switch` (1498) | **the switch**, one theorem over odd `p` and coprime `A, B`: `p ∣ ABC` ⇒ node, `c₄` unit, `ε = ±1`, `#E_ns = p − ε`, `a_p = ε` with the node, `𝔽_pˣ` when split, `μ_{p+1}` when not; `p ∤ ABC` ⇒ `Δ ≢ 0`, `a_p² < 4p`, and a Frobenius `α` with `|α| = √p`, `α + ᾱ = a_p`, `αᾱ = p` |
| `axis_factor` (1549) | `(1 − εT)(1 − εpT) = 1 − ε(p + 1)T + pT²` for `ε² = 1` |
| `lucasV_axis` (1558) | `V_m(ε(p + 1), p) = εᵐ(pᵐ + 1)`, and `V_m(p + 1, p) = pᵐ + 1` (`lucasV_vacuum`) |
| `frobenius_add_verschiebung` (1567), `axis_verschiebung` (1574) | `α + p/α = λ` iff `α² − λα + p = 0`; on the axis `p/ε = εp` and `ε + p/ε = ε(p + 1)` |
| `split_pair_vacuum` (1587) | for prime `p`: `p + 1 = 2√p cosh η`; the Kerr photon `2π(T_L, T_R) = (cosh η, sinh η)`; in `AdS_{d+1}`, `d = 2p/(p − 1)`, degree `p`, the radii `ρ = 1` and `ρ = 1/p` both have Hecke value `p + 1` |
| `kloostermanCurve_Δ`, `kloostermanCurve_c₄`, `kloostermanCurve_zero` (1632) | `y² + xy = x³ + a` has `Δ = −a(1 + 432a)`, `c₄ = 1`; at `a = 0` it is a node, taken to `y'² = x'²(x' + 1/4)` by `y = y' − x'/2` |
| `cayley_eq_tate` (1644) | at `c = 1/4`, `s = 1/2`: the point with Cayley coordinate `u` has `x = TateCurve.xfun u`, `y' = yfun u + xfun u/2`, and `(xfun u, yfun u)` is on `y² + xy = x³` (`TateCurve.nodal_xfun_yfun`) |
| `tate_inversion` (1677) | `xfun u⁻¹ = xfun u`, `yfun u⁻¹ = −yfun u − xfun u` (the node, proved), and `pointX q u⁻¹ = pointX q u`, `pointY q u⁻¹ = −pointY q u − pointX q u` for `0 < ‖q‖ < 1` (`TateCurve.pointX_inv`, `pointY_inv`) |
| `nsmul_eq_zero_iff` (1704) | split node: `n • P = 0` iff `u(P)ⁿ = 1`; the `n`-torsion is `μ_n` |

Helpers not in the table: `some_eq_some`, `nonsingular_param`, `sq_div_eq`, `sq_div_ne`, `tLaw_param_ne`, `some_eq_param`,
`tOf_param`, `tOf_injective`, `valid_tOf`, `add_ne_of_sq_ne`, `sub_ne_of_sq_ne`, `cayley_ne_zero`, `uOf_ne_zero`,
`toUnits_apply`, `nodalAt_equation`, `nodalAt_nonsingular`, `negY_nodalAt`, `slope_nodalAt`, `freyC_map`, `freyAB_map`,
`ringChar_zmod_ne_two`, `zmod_not_both_zero`, `zmod_abc_zero`, `tangentPoly_map`, `isSquare_mul_sq_iff`,
`ringChar_ne_two_of`, `val_c₄_le_one`, `val_u_le_one`, `val_algebraMap_eq_one_iff`, `val_algebraMap_lt_one_iff`,
`frey_isIntegral`, `frey_val_c₄`, `frey_val_Δ`, `frey_integralModel`, `isSquare_map_equiv`, `cayley_injOn`, `tLaw_map`,
`valid_uIn`, `uIn_add`, `uIn_ne_zero`, `two_ne_zero_L`, `s_ne_zero`, `uIn_injective`, `toUnitsIn_injective`.

## A finding: the FLT tree's `apOfModel` at a bad prime is `1 + ε`, not `ε`

The FLT tree defines `W.card = Nat.card W.toAffine.Point` and `traceOfFrobenius = q + 1 − W.card`
(`Def_FLTPrelim_Modularity.lean:70–72`). Mathlib's `Point` holds only nonsingular points, so at a prime of `abc` it
leaves out the node: `#Point = p − ε`, and `apOfModel p = 1 + ε` (`apOfModel_frey_bad`: `2` split, `0` non-split). The
standard `a_p = ε` counts all `p + 1 − ε` points of the reduced model, the node included (`ap_with_node_eq`), and equals
Mathlib's local polynomial `1 − εT` (`frey_padic`). The FLT tree only uses `apOfModel` at good primes
(`IsModularModelOfLevel` asks `IsGoodPrimeFor`), so nothing there is wrong; but anyone reading `apOfModel` at a bad
prime gets `1 + ε`.

## The three places the inversion appears

1. **Golay's twist on `𝔽₈ˣ`** (`RH.Turyn`, `Turyn.lean`, on `origin/main`): Turyn's map glues three Hamming codes,
   one relabelled by field inversion `x ↦ x⁻¹` on `𝔽₈` (`inv8`, `inv8_mul`, `inv8_inv8`). Cited here, not imported.
2. **`−P` on the node and on the Tate curve** (proved here): on the split node the group is `Kˣ` by `u` (`toUnits`) and
   `−P` is `u ↦ u⁻¹` (`uOf_neg`); the Weierstrass `x` sees only `u + u⁻¹` (`x_eq_of_uOf`), so `P` and `−P` share `x`.
   At `c = 1/4` the coordinate `u` is the Tate parameter at `q = 0` (`cayley_eq_tate`), and on the FLT tree's Tate curve
   `𝔾_m/q^ℤ` the same law holds: `pointX q u⁻¹ = pointX q u`, `pointY q u⁻¹ = −pointY q u − pointX q u`
   (`tate_inversion`, from `TateCurve.pointX_inv`, `pointY_inv`).
3. **`Ver = p/Fr` in Hecke**: `λ = α + p/α` is the Hecke factor `α² − λα + p = 0` (`frobenius_add_verschiebung`); the
   Verschiebung is `p` times the inverse of Frobenius. On the axis `(ε, εp)` it is `p/ε = εp` and `λ = ε(p + 1)`
   (`axis_verschiebung`). Kronecker's `T_ℓ ≡ Fr + Ver` on points is `RH.MixedEichlerShimura` (`KroneckerRoots.lean`).

The switch (`frey_switch`): at good primes the pair `(α, p/α)` is on the circle `|α| = √p` and `a_p = 2√p cos θ` is a
rotation (`freyAB_spin_circle`, `freyAB_angle`); at the primes of `abc` the pair is `(ε, εp)` on the real axis and
`ε(p + 1) = ε · 2√p cosh η` is a boost (`split_pair_vacuum`). The split pair `(1, p)` is the record's vacuum
(`lucasV_vacuum`), the Kerr photon, and the Hawking–Page pair of horizons.

## Proved, cited, identified

Proved (in this module, from Mathlib and the tree):

* the node, its location, `Δ`, `c₄`, `c` (casewise and uniform) for every odd `p ∣ ABC`;
* the smooth points: the bijection with `{∞} ∪ {t² ≠ c}`, `#E_ns(K) = |K| − χ(c)` for every finite `K` of odd
  characteristic, `χ_{𝔽_{qⁿ}} = χⁿ`, and the Frey towers `pᵐ − εᵐ`;
* the group law: **the full group isomorphism** with `Kˣ` (split), for Mathlib's own addition on `Point`, and with
  `μ_{q+1}(L)` (non-split) for any `L` containing `√c`; inversion is `u ↦ u⁻¹`; `x = 4c/(u + u⁻¹ − 2)`;
* `a_p = ε` counting the node; `apOfModel = 1 + ε`;
* Mathlib's reduction types and local polynomial for `E_{A,B}/ℚ_p`: minimal, multiplicative, split iff `ε = 1`,
  `localPolynomial = 1 − εT`; and the same over any DVR;
* Alpöge's conductor exponent `1` and `0`;
* the switch; at good primes it uses P2M's Hasse theorem (`WeilConjectures.hasse_elliptic_curve`, committed on
  `origin/main`) through `RH.FreyStitch.freyAB_spin_circle` and `freyAB_matter`;
* the axis algebra (`axis_factor`, `lucasV_axis`, `axis_verschiebung`) and the ties to `lucasV_vacuum`, `vacuum_eq`,
  `photon_temps`, `hecke_one`, `hecke_exchange`;
* the Tate ties: the `q = 0` parameter, the inversion laws at `q = 0` (proved) and `0 < ‖q‖ < 1` (the FLT tree's
  theorems), the torsion of the split node as `μ_n`.

Cited, not proved here:

* **the second ℓ-adic eigenvalue `εp`.** Point counts see only `ε`, the eigenvalue on the inertia-invariant line. The
  pair `(ε, εp)` on `T_ℓ E` comes from Tate's uniformisation `E(ℚ̄_p) ≅ ℚ̄_pˣ/q^ℤ` (twisted by the unramified quadratic
  character when non-split) and the Galois module `0 → ℤ_ℓ(1) ⊗ χ → T_ℓ E → ℤ_ℓ ⊗ χ → 0`. The FLT tree has the Tate
  curve's analytic side (point series, `point_mul_eq_add_of_norm_eq_one`, `pointX_q_mul`, the torsion
  `eq_zero_or_eq_tateParam_unconditional`: `ℓ`-torsion `ζⁱ tʲ`, `tˡ = q`), but neither it nor Mathlib proves that a
  given `E/ℚ_p` with multiplicative reduction *is* a Tate curve, nor the Frobenius action on `T_ℓ`. Only the first
  factor `1 − εT` is proved (`frey_padic`); `axis_factor` is the algebra of the pair, not a statement about `T_ℓ`.
* **"the Galois orbits".** On the node the `n`-torsion is `μ_n` (`nsmul_eq_zero_iff`): Frobenius acts on it as on roots
  of unity, `ζ ↦ ζ^p` (split). The other half of the Tate `ℓ`-torsion, `tʲ` with `tˡ = q`, has `v(t) > 0`, so it
  reduces into the component group, not into the smooth part; the inertia orbit of `q^{1/ℓ}` is what makes `E[ℓ]`
  ramified at `p ∣ ABC` when `ℓ ∤ v_p(Δ)`. That is the statement of the FLT tree's torsion theorem; its link to the
  reduction is not formalized here.
* Kloosterman sums and the twist ladder: `kloostermanCurve_zero` proves only that the `a = 0` member of
  `y² + xy = x³ + a` is the node; the Lachaud–Wolfmann link to Kloosterman sums is the Turyn module's citation.

Identifications (readings, not theorems): "Frobenius collapses from the circle to the axis" is `frey_switch` read with
`split_pair_vacuum`; "the inversion twist" is the three places above; the Hawking–Page reading of the split pair is
`split_pair_vacuum`'s third clause, two real numbers equal to `p + 1`, nothing more.

## Not done, and why

* `WeierstrassCurve.LFunction` itself: its Euler factor at `p` is `localEulerFactor` of the base change to
  `p.adicCompletion ℚ` over `p.adicCompletionIntegers ℚ`. `frey_localPolynomial` is proved for every DVR, so it
  applies there, but its hypotheses are about residues in that ring; translating `p ∣ A` into a statement about the
  residue field of `adicCompletionIntegers ℚ p` was not done. The `ℚ_p`/`ℤ_p` instance (`frey_padic`) is done.
* The norm on `𝔽_{q²}`: `torus_equiv` lands in `μ_{q+1}(L)`; that these are the elements of norm `u^{1+q} = 1` is the
  standard formula for `𝔽_{q²}/𝔽_q`, stated in the docstring, not proved.
* `TateCurve.point_mul_eq_add_of_norm_eq_one` (multiplication on `𝔾_m` is addition on the Tate curve) is cited, not
  imported: our `toUnits` is its exact `q = 0` analogue, proved directly for Mathlib's group law.
* The prime `2` is not treated (the model is not minimal there in general).

## Numerical check

`compute/receipts/2026-12-14_frey_collapse/` (script `compute/sage/frey_collapse/frey_collapse.py`, Sage 10.9):
VERDICT positive. Ten triples (1 + 8 = 9, 5 + 27 = 32, 3 + 125 = 128, 1 + 2·3⁷ = 5⁴·7, 1 + 48 = 49, 1 + 63 = 64,
1 + 80 = 81, 1 + 242 = 243, 32 + 49 = 81, 2 + 3¹⁰·109 = 23⁵), 21 (triple, odd prime of `abc`) pairs: node type, `ε`, Sage's split
type, `a_p = ε`, conductor exponent `1`, `#E_ns(𝔽_{pᵏ}) = pᵏ − εᵏ` for `k ≤ 3` by brute force (up to `𝔽_{109³}`), the
Cayley map on every pair of smooth points (13 132 pairs), the non-split image in `μ_{p+1}`; 60 good primes with
`a_p² < 4p`. 0 failures.
