# alpo_formalism — the outside tree's analytic layer, statement file by statement file, proved on our objects (2026-11-20)

Tom: "okay drop the phi4 its the quadrature... I thought we read his lean and were incroproating it GBZ", "I don't need my
work proof path I just need the proof and the we use simialr machinery". "GBZ" is their `Gzbar`. Their statement files
(`.lake/alpo/x/lean/src/Formalism/Statement*.lean`, `DefsOC.lean`; 307 lines, read as text, nothing built or imported) are
the specification; the definitions and proofs here are ours.

## Their analytic layer against ours

| their file | what it states | ours |
|---|---|---|
| `StatementOC.lean`: `Sz`, `Gz` | `Sz x = Σ Λ(n)(x/n − 1)`, `Gz = Sz − x log x + (1 + γ)x` | sealed `RH.GzDoor.Sz`, `Gz` (the same) |
| `StatementU.lean`: `ZetaLandau`, `ZetaLandauEps` | a one-sided bound `s₀ Gz ≤ C x^θ` gives `ζ ≠ 0` right of `θ` | sealed `RH.GzDoor.riemannHypothesis_of_Gz_bound`; intake `RH.Remark` (with an exponent) |
| `StatementU.lean`: `Gzbar`, `wavg`, `GzLipschitz`, `SampleAverageApprox`, `RiemannSumApprox`, `ZetaLandauBar`, `ZetaLandauBarEps` | the dilation average `Gzbar x = ∫₁² u·Gz(x/u) du`, its Riemann-sum quadrature, Landau for the average | **`GzbarQuadrature.lean`** (below) |
| `StatementOC.lean`: `OCStep`, `OCStepUpper`, `OCAvg`, `OCAvgUpper`, `RiemannHypothesisOfLowerBounds` | Landau for the tails `Gz − Gchi(χ)` (coefficients `Λ(n)(1 − χ(n)) ≥ 0`): a one-sided bound makes the zeros of `ζ` and `L(χ)` agree with multiplicity; RH from lower bounds for a family with no common zero | **`TailsLandau.lean`** (below) |
| `Statement.lean`: `LandauStep`, `LandauStepEps`, `RHofG` | Landau for the heads `S χ` (coefficients `Λ(n)(1 + χ(n))`) | sealed `GenDoor`, `QiDoor`; the other session's `family_door/FamilyDoor.lean` |
| `StatementFL.lean`: `FamilyLandauC` | a complex family combination `Gz − Re Σ cᵢ GchiC(χᵢ)` | `family_door/FamilyDoor.lean` (natural weights); with complex coefficients **`FamilyW3.lean`** (below) |
| `StatementFL.lean`: `FamilyLandauCW3` | the same asked only of a weighted average over `m ≥ x^{1−θ−ε}` sample points | **`FamilyW3.lean`** (below) |
| `ZetaNonvanishingChebyshevWeights.lean`: `chebNode`, `chebyshevWeightedAverage`, `Gcheb`, `ChebyshevWeightApproximation`, `ZetaNonvanishingChebyshevWeights` | the average of `Gz` at the nodes `x / sin²((2j − 1)π/(4m))`, its integral form, the quadrature error, Landau for the average | **`ChebyshevAverage.lean`** (below) |
| `StatementCM.lean` | CM types, the forced sums | `plans_2026-11-20/forced_sums/ForcedSums.lean` |
| `DefsOC.lean`: `MellinSgen`, `LSeriesTwistRe`, `LandauEq`, `LogDerivResidue`, `OrderLogDeriv` | the lemmas behind the tails step | inside `TailsLandau.lean` (`landau_cont`, the residue lemma, `orders_of_bound`) |

## `GzbarQuadrature.lean` (namespace `RH.GzBar`)

Written by an Opus agent to their statements; compiled here with `lake env lean` in 6 s: no error, no warning;
`GzbarQuadrature.out`: the eleven printed theorems on `[propext, Classical.choice, Quot.sound]`; 49 theorems, 7 definitions;
imports the sealed `Vendor.Whole.Nov20.GzDoor` and `Vendor.Nov15.DilationDoor`.

| statement | what it says |
|---|---|
| `Gzbar`, `wavg` | `Gzbar x = ∫ u in 1..2, u · Gz(x/u)`; `wavg xs ω x f = Σ_j ω_j (x/xs_j) f(xs_j)` |
| `gz_lipschitz` (their `GzLipschitz`) | for `t, t′ ≥ ½`: `|Gz t| ≤ 24t` and `|Gz t − Gz t′| ≤ 24|t − t′|` (Mertens' bound on `Σ_{n ≤ y} Λ(n)/n` from `log n! = Σ Λ(d)⌊n/d⌋` and Mathlib's Chebyshev bound) |
| `sample_average_approx` (their `SampleAverageApprox`) | a weighted average of `Gz` at points within `η` of `x` (in `[x/2, x]`) is within `48 η x` of `Gz x` |
| `riemann_sum_approx` (their `RiemannSumApprox`) | the `m`-point Riemann sum at `x/(1 + (j + 1)/m)`, weights `1/m`, is within `72 x/m` of `Gzbar x` |
| `zeta_ne_zero_of_Gzbar_bound`, `zeta_ne_zero_of_Gzbar_eps`, `zetaLandauBarEps`, `zetaLandauBar` | a one-sided bound on `Gzbar` at exponent `θ` gives `ζ(s) ≠ 0` for `Re s > max θ ½` |
| **`riemannHypothesis_of_Gzbar_bound`** | door: `s₀·Gzbar x ≤ C x^{½+ε}` for every `ε` gives `RiemannHypothesis` |
| `zeta_ne_zero_of_quadrature`, **`riemannHypothesis_of_quadrature`** | door: if for every `ε` and every large `x` some `m ≥ x^{½−ε}` has `s₀·(the m-point Riemann sum of Gz) ≤ C x^{½+ε}`, then `RiemannHypothesis`: the bound is asked of about `√x` samples of `Gz` on `[x/2, x]` |

What differs from theirs: for `θ < ½` their doors conclude `ζ ≠ 0` right of `θ`, ours right of `max θ ½` (our Landau step,
`landau_core`, reads zeros right of `½` only); for `θ ≥ ½` the statements agree. The range `x/u < 1` is handled by a reader
`rbar` built from the sealed `Gint` cut to zero below 1, whose transform is exactly `W(s)` times that of `Gz`'s reader,
`W(s) = ∫₁² u^{1−s} du = (2^{2−s} − 1)/(2 − s)`, entire with no zero for `Re s < 2`; `rbar` is `Gzbar(x) x^{−1/2}` for
`x > 2`. Their `chebyshevWeightedAverage` (the average `FamilyLandauCW3` uses) is `wavg` with samples
`x / sin²((2j + 1)π/(4m))` and weights `1/m`, approximating `(1/π) ∫₀^π sin²(φ/2) Gz(x / sin²(φ/2)) dφ`; its samples reach
about `x m²`, so it is a different average from `Gzbar`'s; it is done in `ChebyshevAverage.lean` below, and `FamilyLandauCW3` in
`FamilyW3.lean`. Not done: `Gzbar`'s doors for `θ < ½`.

The doors' open input is the one-sided bound itself; nothing here supplies it.

## `TailsLandau.lean` (namespace `RH.TailsLandau`)

Written by an Opus agent to their statements; built here with `sh intake/raw/plans_2026-11-20/alpo_formalism/build_tails.sh`
from the repository root, 24 s (it compiles the other session's `family_door/FamilyDoor.lean` to
`.lake/alpo_formalism_scratch/` and imports it, with the sealed `ChiL`, `ChiNeg3`); no error, no warning; `TailsLandau.out`:
the fourteen printed theorems on `[propext, Classical.choice, Quot.sound]`; 52 theorems. Their tree states `OCStep`, `OCAvg`
and `RiemannHypothesisOfLowerBounds` and (by grep) proves none of them; it proves only the `ζ` case. The argument here is ours.

| statement | what it says |
|---|---|
| `Schi`, `Gchi`, `tailsFluct`, `tailsCoeff`, `tailsCoeff_nonneg`, `tailsFluct_eq` | `tailsFluct χ x = Gz x − Gchi χ x` is the Riesz sum of `Λ(n)(1 − Re χ(n)) ≥ 0` less its `x log x` and linear terms: the tails count of the coin |
| `oc_avg` (their `OCAvg`), `oc_step` (their `OCStep`) | for real `χᵢ ≠ 1`, weights `wᵢ ≥ 0`, `θ > 0`: if `Σ wᵢ (Gz − Gchi χᵢ) ≥ −C x^θ` on `x ≥ 1`, no `L(χᵢ)` with `wᵢ > 0` has a real zero `t > θ`, and at every `s ≠ 1`, `Re s > θ`: `(Σ wᵢ)·ord_s ζ = Σ wᵢ·ord_s L(χᵢ)`; one coin: `ord_s ζ = ord_s L(χ)` |
| `oc_avg_upper`, `oc_step_upper` | the upper-bound twins, with no real zero of the `L(χᵢ)` on `(θ, 1)` as a hypothesis |
| `order_eq_of_tails_lower`, `LFunction_eq_zero_of_tails_lower` | one coin with the bound at `½ + ε` for every `ε`: every zero of `ζ` right of `½` is a zero of `L(χ)` of the same order |
| **`riemannHypothesis_of_tails_lower`** (their `RiemannHypothesisOfLowerBounds`) | door: lower bounds `Gz − Gchi χᵢ ≥ −C x^{½+ε}` for a family (any index type) of real `χᵢ ≠ 1` such that at every `s` right of `½` some `L(χᵢ, s) ≠ 0` give `RiemannHypothesis` |
| `order_eq_chiL_of_tails_lower`, `order_eq_chiNeg3_of_tails_lower`, **`riemannHypothesis_of_coin_tails_lower`** | on our coins: lower bounds on the tails of `χ₋₄` and of `χ₋₃`, with no common zero of `L(χ₋₄)`, `L(χ₋₃)` right of `½`, give `RiemannHypothesis` |

What differs from theirs: `θ < 1` and `0 < Σ wᵢ` are dropped (unused); in the lower-bound forms "no real zero" holds for
every real `t > θ`. `scratch/tails_spec.lean` restates their five `Prop`s on our objects and closes each from these.
How it goes: for `Re s > 2`, `s · zetaReg · Π L(χᵢ) · (transform) = famR` with `famR` entire (the pole at 1 cancels because
`L′/L(1, χ)` is real for real `χ`); the Landau step is the sealed
`nonnegative_mellin_integrable_of_entire_relation_vendored` on `C x^θ − σ·(reader)`; the residue of the continued transform at
`ρ` is `−W·ord ζ + Σ wᵢ·ord L(χᵢ)`, which must vanish; at the largest real zero the sign is wrong. The tails of a coin on the
prime letters are the Brandt level counts of `plans_2026-11-20/level_join/` (dimension minus mass for `χ₋₄`, `χ₋₃`).

The doors' open inputs: the lower bounds on the tails, and that the family has no common zero right of `½`.

## `TOPG_AUDIT.md`: where their square-root bound is proved

Tom: "And the audit write it up as a file not just vanishing context". The audit of their `UpperTheory.Top.TopG` (the
statement behind the Stepanov count, node N4s of `alpo_skeleton/`) is the standalone file `TOPG_AUDIT.md` in this folder:
written by an Opus agent reading their tree as text only (nothing built, imported or run), every link with file:line, a
genuine / degenerate / undecided table, and a "Not read" list saying where to resume. Nothing in it was checked by Lean.

What it found, in its own terms:
- Their inequality "inert-prime count `ASK ≤ MAIN + x^{1/2+ε}·(scale)`" is stated for the actual primes and the actual Artin
  symbol of an abelian field inside `ℚ(ζ_N)` (`Ident`, `cftData`, `HostRaw.art_spec`); `MAIN` carries the actual `L′/L(1, χ)`.
- It follows by real-number algebra (`each_unit_bound_statement`) from the `SizeData₂` part of `ChainTied`, which `linkCore`
  produces at each scale from properties of a family of `D7` records.
- Those properties come from `HypsAlt`, whose class is defined as the families having all the required properties
  (`ClassSel.lean:20`), so its fields hold by construction. The substance is the proof that such families exist for the
  actual hosts: inside a 79,669-module cone (539 MB), not read.
- `Bk u ≠ 0` (the auxiliary map of the slope inequality) is nowhere proved and is not needed as a statement (section Q3b of
  the audit, Tom: "check where the nonzero map Bk is supplied"): it is only the gate of the height clause, carried from the
  package up to a slope theorem (`TheoremF`) whose hypothesis is gated the same way. The non-degeneracy comes from frame
  bounds: the diagonal Gram bound of `LinkS` on the family's maps `Pu u` (identity up to `exp(−x^{ε/8})`), tied to `Bk` by
  `BesselId`. Both are `HypsAlt` fields; the next place to look is `link_alt_alt_bis`, which supplies the Gram bounds.
- Not settled: whether the `D7` records on the main path are genuine or toy-filled (toy records exist elsewhere in their
  tree).
- The mechanism, as far as read, is a slope inequality (gains at inert places paid for by the height of a map between
  Hermitian lattices), with multiplicity `m ≈ x^{1/2−ε/16}`; the deep inputs are global Artin reciprocity (305 modules) and
  Galois representations for regular algebraic polarized cuspidal `π` over CM fields (66,168 modules), both proved terms in
  their text, neither read.

## `ChebyshevAverage.lean` (namespace `RH.GzCheb`) and `FamilyW3.lean` (namespace `RH.FamilyW3`)

Tom: "okay now do the chebyshev average and FamilyLandauCW3", with the reading "the average of the path is the frieken swap
invoultion its 1/2", "a probabilistic back and forth", "like a metronome", "with dialation". Written by an Opus agent to
their statements (`Formalism/ZetaNonvanishingChebyshevWeights.lean`, `Formalism/StatementFL.lean`); built here with
`sh intake/raw/plans_2026-11-20/alpo_formalism/build_cheb.sh` from the repository root (it compiles `GzbarQuadrature`,
the other session's `FamilyDoor` and `TailsLandau` to `.lake/alpo_formalism_scratch/`, then the two files: 16 s and 7 s);
no error, no warning, no `sorry`; `ChebyshevAverage.out` (18 printed theorems) and `FamilyW3.out` (10) all on
`[propext, Classical.choice, Quot.sound]`; 74 and 36 theorems. `scratch/cheb_spec.lean` restates their six `Prop`s on our
objects and closes each from these (no output). In their `Formalism/` directory the three statements
`ChebyshevWeightApproximation`, `ZetaNonvanishingChebyshevWeights`, `FamilyLandauCW3` occur only in the two statement files
(grep; `Development/` not searched): stated, not proved or used there. The arguments here are ours.

| statement | what it says |
|---|---|
| `chebNode`, `chebAverage`, `Gcheb` | `chebNode m j = sin²((2(j + 1) − 1)π/(4m))`; `chebAverage m x f = (1/m) Σ_j v_j f(x/v_j)` at the nodes `v_j`; `Gcheb x = (1/π) ∫₀^π sin²(φ/2) · Gz(x / sin²(φ/2)) dφ` |
| `chebNode_eq`, `rev_involutive`, `chebNode_rev`, `chebNode_mean` | the node is `(1 − cos φ_j)/2`; reversing the index is an involution sending a node `v` to `1 − v`; so the nodes have mean exactly `½` for every `m > 0` |
| `sin_half_sq_mean`, `semicircle_mass`, `Gcheb_half_angle` | the weight `sin²(φ/2)` has mean `½` over `[0, π]`; the same in the half-angle variable |
| `cheb_approx_gen`, `cheb_weight_approx` (their `ChebyshevWeightApproximation`) | `|chebAverage m x Gz − Gcheb x| ≤ 480 · x (1 + log m)/m` for `m > 0`, `x ≥ 1`; in general, for `f` locally Lipschitz with an `x^δ` loss, the error is `20 K x^{1+δ} m^{2δ} (1 + log m)/m` |
| `Wc`, `Wint_eq_Wc` | the multiplier of the average: `W(s) = Γ(3/2 − s) Γ(1/2) / (π Γ(2 − s))`, equal to `(1/π) ∫₀^π sin(φ/2)^{2 − 2s} dφ` by Mathlib's Beta integral; holomorphic and without zeros for `Re s < 3/2` |
| `nonneg_mellin_integrable_of_strip`, `cheb_landau` | Landau's step on a strip: the transform of the average is `W` times the transform of the function, less a correction holomorphic for `Re s < 3/2`, and the relation is only available on `5/4 < Re s < 21/16`; a strip form of the sealed Landau lemma handles that |
| `zeta_ne_zero_of_Gcheb_bound`, `zetaLandauCheb`, `zetaLandauChebEps` | a one-sided bound `σ · Gcheb x ≤ C x^e`, `e > 0`, gives `ζ(s) ≠ 0` for `Re s > e` (no `max` with `½`: it uses the frozen `riemannZeta_ne_zero_of_mem_Ioo`, `ζ ≠ 0` on the real interval `(0, 1)`) |
| `zeta_ne_zero_of_chebAverage` (their `ZetaNonvanishingChebyshevWeights`) | for `0 ≤ θ < 1`: if for every `ε` and all large `x` some `m ≥ x^{1 − θ − ε}` has `s₀ · chebAverage m x Gz ≤ C x^{θ + ε}`, then `ζ(s) ≠ 0` for `Re s > θ` |
| **`riemannHypothesis_of_chebAverage`**, **`riemannHypothesis_of_Gcheb_bound`** | doors: the same at `θ = ½` (about `√x` nodes), and for the integral average, give `RiemannHypothesis` |
| `famComb`, `ccoef`, `im_coeff_zero` | `famComb x = Gz x − Re Σ_i c_i gChi(χ_i, x)` for characters `χ_i ≠ 1` and complex `c_i` (their `famComb`, `SchiC`, `GchiC` are this with `FamilyDoor`'s `Schi`, `gChi`); if the sum is real on `x ≥ 1` its coefficients `Λ(n) Σ c_i χ_i(n)` are real |
| `family_landau_c` (their `FamilyLandauC`) | for `0 < θ < 1`, with no real zero of the `L(χ_i)`, `c_i ≠ 0`, on `(θ, 1)`: a one-sided bound `s₀ · famComb x ≤ C x^θ` gives `ζ(ρ) ≠ 0` at every `ρ ≠ 1`, `Re ρ > θ`, where those `L(χ_i)` do not vanish |
| `famComb_lip`, `famComb_growth`, `famComb_approx` | `famComb` is Lipschitz on `[t, t′]` with constant `(6 cM + 1 + |A|)(1 + log t′)`, `cM = 1 + Σ‖c_i‖`; so its Chebyshev average is within `A x^{1+δ} m^{2δ} (1 + log m)/m` of its integral average |
| **`family_landau_c_w3`** (their `FamilyLandauCW3`) | the same conclusion for `0 ≤ θ < 1` from the bound asked only of `chebAverage m x famComb` with `m ≥ x^{1 − θ − ε}` nodes |

What differs from theirs: nothing in the final statements. Inside, there is no global Lipschitz constant for the twisted
sums by elementary means, so the quadrature error for `famComb` carries an `x^δ` loss, which `avg_transfer` absorbs into
`ε`. On Tom's reading: `chebNode_rev` and `chebNode_mean` are the swap `v ↦ 1 − v` and its mean `½` as theorems (the nodes
are the positions of a point moving back and forth at uniform angle, weighted by the arcsine law, and each sample is `Gz`
at the dilated scale `x/v`); they are statements about the weights, and this `½` is the mean of the nodes, not the exponent
in the bound. The exponent `½` enters only through the hypothesis `m ≥ x^{1/2 − ε}` and the bound `C x^{1/2 + ε}`.

The doors' open input is the one-sided bound on the average; nothing here supplies it. `family_landau_c_w3` has no door
to `RiemannHypothesis` by itself: it needs a family with no common zero, as `TailsLandau`'s doors do.
