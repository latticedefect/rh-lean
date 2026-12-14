# cm_corners: the two CM corners `j = 1728` and `j = 0` in the billiard, in Turok's family and in every Brandt trace (2026-12-14)

Tom, 2026-12-14: "Yes, build both" (the corners in Hartnoll–Yang's billiard and Turok's cosmologies, and the Brandt traces
as class-number sums), under the standing "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/CMCorners/CMCorners.lean`, module
`Vendor.Whole.Dec14.CMCorners.CMCorners`, namespace `RH.CMCorners`. It is **not yet imported by `Vendor.lean`** (a shared
file; the parent session adds it). It imports `RH.Exchange167`, `RH.FabricEntropy` and Mathlib (`NumberTheory.Modular`,
`AlgebraicGeometry.EllipticCurve.Weierstrass` and `.Affine.Basic`, `LegendreSymbol.JacobiSymbol`,
`Tactic.NormNum.LegendreSymbol`, `Analysis.Calculus.Deriv.MeanValue`). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`).
Built with `lake build Vendor.Whole.Dec14.CMCorners.CMCorners`; `Axioms.lean` here prints the axioms of its 73 theorems
into `axioms.out`: 68 depend on `[propext, Classical.choice, Quot.sound]`, 5 on `[propext, Quot.sound]`; no `sorry`, no
`native_decide`. Written fresh from the thesis text and the built tree; no older thesis Lean used.

Receipt: `compute/receipts/2026-12-14_cm_corners` (script `compute/sage/cm_corners/cm_corners.py`), VERDICT positive.

## Sources

`new-physics/thesis_final`, Chapter 4 (`04_substrate/chapter.md`, read from the scratch copy):

* l. 1139–1150: the billiard is half the fundamental domain of `Γ(1)`; its two orbifold corners `i`, `ρ`; Turok's
  `m = −1` and `m = e^{±iπ/3}` (`x = 3`) at `τ = i`, `ρ`.
* l. 1187–1200: the finite-order elements `S`, `TS`, `ST`, their fixed points and cone angles; l. 1205–1248: `ν₂ = ν₃ = 0`
  for `Γ₀(p)` iff `p ≡ 11 (mod 12)`.
* l. 1263–1310: "Turok's whole real family lies on the walls" *[theorem]*: `j(x) = 256(x − 3)³/(x − 4)` (l. 1275), the
  wall table (l. 1279–1289), `dj/dx = 256(x − 3)²(2x − 9)/(x − 4)²` and the minimum 1728 at `x = 9/2` (l. 1291–1293).
* l. 1374–1406: the elliptic row of the four-term table: Eichler's trace formula `tr B_n = Σ_s H_167(4n − s²)`, the
  `n = 2` example (l. 1394), Moore's `N(D) = h(D)` (l. 1403), "Turok's two cosmologies are the two summands with extra
  automorphisms, weights ½ and ⅓" (l. 1405).
* l. 4743–4869: the scope of the BPS comparison ("a disciplined comparison, not a derived identification").
* l. 9713–9745 (§4.5.6): the Atkin–Lehner `W₁₆₇` as the black mirror, `W² = I`, `[W, T_q] = 0`, `15 = 13 + 2`.

Mathlib: `ModularGroup.stabilizer_I`, `stabilizer_ρ`, `stabilizer_of_ne`, `exists_smul_mem_fd`, `WeierstrassCurve.j`,
`legendreSym.eq_pow`, `jacobiSym.mod_right`, `jacobiSym.at_neg_one`. The tree: `RH.Exchange167` (`w`, `eichler_mass`,
`eichler_mass_eq`, `w_census`), `RH.FabricEntropy` (`attractor`, `attractor_root`, `attractor_im_pos`), `B167`, `B3_167`,
`RH.Thesis.Ramanujan167.frob167`. Grepping `Vendor/` found no elliptic-point or `j`-function results to reuse (the FLT
vendor's `legendreCurve` was not used).

## Theorems

| Theorem | Statement |
|---|---|
| `S_smul_I`, `ST_smul_ρ` | `S i = i`, `(ST)ρ = ρ` (`ρ = e^{2πi/3}`) |
| `S_order_two`, `ST_order_three` | `S ≠ ±1`, `S² = −1`; `ST, (ST)² ≠ ±1`, `(ST)³ = −1`: orders 2 and 3 in `PSL₂(ℤ)` |
| `mem_stabI`, `mem_stabρ`, `stabI_card`, `stabρ_card` | the stabilizers in `SL₂(ℤ)`, `{±1, ±S}` and `{±1, ±ST, ±T⁻¹S}`, of orders 4 and 6 |
| `fd_fixed_point`, `T_smul_ρ` | in the closed fundamental domain only `i, ρ, 1 + ρ` have stabilizer `≠ ±1`; `1 + ρ = Tρ` |
| `elliptic_points` | every elliptic point of `PSL₂(ℤ)` is equivalent to `i` or `ρ` |
| `smul_ρ_ne_I` | `i` and `ρ` are not equivalent (stabilizer orders 6 ≠ 4) |
| `corner_weights` | `2w = |Stab|` at the tree's classes 0 (`w = 2`) and 11 (`w = 3`) |
| `attractor_I`, `attractor_ρ`, `attractor_one_add_ρ` | `RH.FabricEntropy.attractor` at `(0, 1)`, `(−1, 1)`, `(1, 1)` is `i`, `ρ`, `1 + ρ` |
| `card_eq_mass_add` | weights in `{1, 2, 3}`: `h = Σ 1/w + ½#{w = 2} + ⅔#{w = 3}` |
| `prime_mod_twelve`, `jacobi_neg_four`, `jacobi_neg_four_eq`, `jacobi_neg_three`, `jacobi_values_167` | `p > 3` prime is `1, 5, 7, 11 (mod 12)`; `(−4/p)` by `p mod 4`; `(−3/p)` by `p mod 12`; `(−4/167) = (−3/167) = −1` |
| `class_number_formula` | mass `(p − 1)/12` and the census by residue mod 12 (hypotheses) give `h = (p − 1)/12 + ¼(1 − (−4/p)) + ⅓(1 − (−3/p))` |
| `class_number_closed`, `class_number_eleven` | `12h = p − 1, p + 7, p + 5, p + 13` at `p ≡ 1, 5, 7, 11`; at `p ≡ 11`, `12h = p + 13` |
| `class_number_167` | the formula at 167 from the tree's weights, mass and census: `h = 15` |
| `turokX_sub_three`, `turokX_sub_four`, `jLegendre_eq_jTurok` | `x − 3 = (m² − m + 1)/m`, `x − 4 = (m − 1)²/m`; Legendre's `j(m) = 256(x − 3)³/(x − 4)` |
| `legendreCurve_equation`, `_Δ`, `_c₄`, `_isElliptic`, `legendreCurve_j` | `y² = x(x − 1)(x − m)`: `Δ = 16m²(m − 1)²`, `c₄ = 16(m² − m + 1)`, elliptic for `m ≠ 0, 1`, char ≠ 2; Mathlib's `j` is `jLegendre m` |
| `snCurve_equation`, `_Δ`, `_c₄`, `snCurve_j` | `Y² = X(X² + 2(1 + m)X + (1 − m)²)`: `Δ = 256m(m − 1)⁴`, `j = 16(m² + 14m + 1)³/(m(m − 1)⁴)` |
| `turok_chart`, `quartic_to_snCurve`, `snCurve_to_quartic`, `quartic_snCurve_inverse` | Turok's `y² = (1 − x²)(1 − mx²)` in the chart `u = 1/x`, `v = y/x²`, and the birational maps to `snCurve m` and back, mutually inverse |
| `quartic_to_legendre` | `(u, v) ↦ (u², uv)` maps the quartic onto Legendre's curve, `(−u, −v)` to the same point |
| `jSn_turokX`, `jSn_values`, `jSn_sub_1728` | `sn`'s torus: `j = 16(x + 12)³/(x − 4)²`, `= 1728, 54000, 287496, 0, 1728` at `x = 0, 3, 9/2, −12, 36`; `j − 1728 = 16x(x − 36)²/(x − 4)²` |
| `turokX_neg_one`, `turokX_eq_three`, `turokX_one_add_ρ`, `turokX_eq_nine_halves` | `m = −1 ↦ x = 0`; `m² − m + 1 = 0 ↦ x = 3` (`m = 1 + ρ = e^{iπ/3}`); `x = 9/2 ⟺ m ∈ {2, ½}` |
| `jTurok_values`, `jTurok_sub_1728`, `hasDerivAt_jTurok` | `j(0) = 1728`, `j(3) = 0`, `j(9/2) = 1728`; `j − 1728 = 64x(2x − 9)²/(x − 4)`; `dj/dx = 256(x − 3)²(2x − 9)/(x − 4)²` |
| `wall_curvature`, `wall_arc`, `wall_half`, `wall_far`, `jTurok_isMinOn`, `jTurok_ofReal` | `x < 0 ⇒ j > 1728`; `0 < x < 3 ⇒ 0 < j < 1728`; `3 < x < 4 ⇒ j < 0`; `x > 4 ⇒ j ≥ 1728`, `= 1728` only at `9/2`; the minimum on `x > 4`; real for real `x` |
| `legendre167_eq` | the computable Euler-criterion symbol is Mathlib's `legendreSym 167` |
| `mem_traceRange`, `nodup_traceRange` | the list `traceRange n` is exactly `{s ∈ ℤ : s² ≤ 4n}`, each once |
| `brandt_traces` | `Tr` of `1, B₂, B₃, B₄, B₆, B₈, B₉, B₁₂` at 167: `15, 4, 6, 20, 4, 18, 27, 30` |
| `eichler_sums` | `Σ_{s² ≤ 4n} H(4n − s²)` at 167, `n = 1..12`: `15, 4, 6, 20, 8, 4, 14, 18, 27, 16, 12, 30` |
| `trace_formula` | **Eichler's trace formula at 167** for `n = 1, 2, 3, 4, 6, 8, 9, 12` |
| `hurwitz_values`, `split_167`, `eichler_two_terms` | the `H` values for `n ≤ 6`; the zeros (`D = 15, 20, 23`) are splitting; `Tr B₂ = H(8) + 2H(7) + 2H(4)` |
| `eichler_one_corners`, `eichler_one_eq_class_number_formula` | at `n = 1`: `15 = 2H(0) + 2H(3) + H(4)`, `2H(0) = Σ 1/w`, `H(4) = 1/w₀ = ½`, `H(3) = 1/w₁₁ = ⅓`; the `n = 1` sum is the class-number formula |
| `eichler_term_attractor` | each term `(s, n)`, `s² < 4n`, is `RH.FabricEntropy.attractor s n`, the root in `ℍ` of `z² − sz + n` |
| `mirror` | `W167` (permutation of `frob167`): `W² = 1`, `WB₂ = B₂W`, `WB₃ = B₃W`, `Tr W = 11` (so `13 + 2`) |
| `sqrt_four` | helper, `√4 = 2` |

## Proved, cited, identified

**Proved** (from Mathlib and the tree): everything in the table. In particular item 1 of the plan is fully proved,
including "only" (from Mathlib's `stabilizer_of_ne`); item 3's algebra (the thesis's formula re-derived, as Mathlib's
`j` of Legendre's curve, with every wall case, the derivative and the minimum); item 4's identities at 167 for every
`n` whose `B(n)` the tree has.

**Cited, used as hypotheses or data:**

* Eichler's mass formula and Deuring's census (item 2): hypotheses of `class_number_formula`; at 167 they are the tree's
  data. The receipt checks both at every prime `5 ≤ p < 3000`. That `p ≡ 11 (mod 12)` is also `ν₂ = ν₃ = 0` for `Γ₀(p)`.
* That the class weight of the supersingular `j = 1728` (resp. `0`) is `|Z[i]^×|/2` (resp. `|Z[ρ]^×|/2`), the corner's
  stabilizer order in `PSL₂(ℤ)` (Deuring). `corner_weights` is only the numerical match.
* The `j`-function on `ℍ` (not in Mathlib): that `j` is real exactly on the billiard's walls with the ranges
  `[1728, ∞)`, `[0, 1728]`, `(−∞, 0]`, and that `λ(iK'(m)/K(m)) = m`. So "the real family lies on the walls" is the
  sign table proved here plus this cited fact. The receipt checks both numerically. Hartnoll–Yang's `β` variables
  (their eq. 3) are not formalised. That `(u, v) ↦ (−u, −v)` is the half-period `z ↦ z + 2K` of `sn` is cited.
* Eichler's trace formula itself (Gross 1987 §1; Pizer 1980): only its instances at 167 are proved. The class numbers
  `h(−e)`, `3 ≤ e ≤ 48`, are cited data (Sage, in the receipt's log). The Hecke recursions defining `B₄ … B₁₂` are cited
  and checked against Sage's `hecke_matrix(n)`. `W167 = hecke_matrix(167)`, Gross's `B(p)`, the Atkin–Lehner involution,
  is cited and checked in the receipt (post hoc).

**Identifications, not proved:**

* Moore's `N(D) = h(D)` and "every Brandt trace is a sum over BPS attractor configurations" (l. 1403). Ch 4's own scope
  note (l. 4743–4869) stands: Moore's count needs primitive charge lattices of a stated compactification, no charge
  vector, prepotential or Killing spinor has been built for a cell, and a supersingular `j` mod 167 is not by itself a
  complex CM modulus of a Moore attractor. What is proved is the algebra: each `H` term is a sum of class numbers of CM
  orders, and its CM point is `RH.FabricEntropy`'s attractor of `(s, n)`.
* That Turok's time modulus and Hartnoll–Yang's space modulus are the same point (l. 1311–1320): not touched.

## Findings

* **A convention.** The thesis's `j(x) = 256(x − 3)³/(x − 4)` is the `j` of the period ratio `τ = iK'/K`, i.e. of
  Legendre's curve, the torus `ℂ/⟨2K, 2iK'⟩` of `sn²`. The thesis's sentence names the curve `y² = (1 − x²)(1 − mx²)`,
  on which `sn` itself lives (periods `4K, 2iK'`); that curve is 2-isogenous to Legendre's and has
  `j = 16(x + 12)³/(x − 4)²`. Both are `1728` at `x = 0`, but at `x = 3` `sn`'s torus has `j = 54000` (discriminant `−12`,
  same field `ℚ(√−3)`, not the maximal order), and its `j = 0` point is `x = −12`. So "Turok's `x = 3` universe is the
  `j = 0` corner" is true for `τ = iK'/K`, not for the torus of `sn`. Proved both ways in Lean; checked numerically.
* The thesis's `H_p` (l. 1387–1389, "restricted to the orders in which `p` does not split") leaves out the ramified weight
  ½ and the conductor rule. Neither matters at 167 for `4n < 167`; both matter in general (the receipt's control at
  `p = 5` caught the conductor rule in the script's first run).
* Item 5: there is no theorem-level join between `W₁₆₇` and `RH.HorizonHecke`'s `s ↦ 1 − s`. `hecke_exchange` swaps the
  two Satake roots at one prime `q ∤ 167` (the small and large hole at one temperature); `W₁₆₇` is the sign at the level
  of the global functional equation `Λ(s) = ±Λ(2 − s)`. They are different involutions; the module says so in its
  docstring and proves the mirror's own properties (`mirror`) fresh.
