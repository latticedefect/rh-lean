# blowup_reader — notes (2026-11-16)

Tom: "there should be a way to take the prime and get a banach fixed point to a polynomimila or closed form", "fix it.. blow ups
tell us something", "Yes, write it". Looked up first: the sections door (`plans_2026-11-14/sections/`: `normSq`, `wt`,
`FiniteNorm`, `eulerDet`, `grass`, `riemannHypothesis_of_dist_xi`), the sealed `RH.Thesis.BanachWiden` doors, the Bridge's
`WardGrassmann.riemannHypothesis_of_wardConvergence` (LIVE_PROOF §7; not in this DAG), runs `2026-11-14_ward_sections`,
`2026-11-16_blowup_reader`.

## `PrimeFixedPoint.lean` (`RH.BlowupReader`; imports `Sections`, `SectionsLevel` from `.lake/intake_build/`)
`sh intake/raw/plans_2026-11-16/blowup_reader/test.sh PrimeFixedPoint` (`PrimeFixedPoint.out`): no errors, no warnings, no `sorry`;
every theorem on `[propext, Classical.choice, Quot.sound]`.

| name | statement |
|---|---|
| `wt_div_le` | `p ≥ 1`, `a ≤ b`: `wt a b (v/p) ≤ p^{1−2a} wt a b v` |
| **`normSq_comp_mul_le`** | `p ≥ 1`, `a ≤ b`, `FiniteNorm a b f`: `normSq a b (f(p·)) ≤ p^{−2a} normSq a b f` (one prime's dilation contracts in the strip norm) |
| `primeMap p h f` | `u ↦ h u + f(pu)`, the per-prime map; its fixed point is `Σ_k h(p^k ·)` |
| `primeMap_iterate_sub` | `T_p^k f − T_p^k g = (f − g)(p^k ·)` |
| **`primeMap_contracts`** | `‖T_p^k f − T_p^k g‖² ≤ (p^k)^{−2a} ‖f − g‖²`: geometric contraction, constant `p^{−a}` per step |
| **`mellin_fixedPoint`** | `F = h + F(p·)` on `(0, ∞)`, both Mellin-convergent at `s`: `(1 − p^{−s}) 𝓜F(s) = 𝓜h(s)` (the closed form: the local Euler factor) |
| `partialDet P s` | `eulerDet` over the primes `≤ P` |
| **`riemannHypothesis_of_corrected_tendsto`** | for any correction `W`, if `ζ(s)·partialDet P s·W P s → 1` as `P → ∞` at every `½ < Re s < 1`, RH (onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`) |

## What is proved and what is open
* One prime: a genuine Banach contraction in the sections door's norm (constant `p^{−a} < 1` for `a > 0`), with the Euler factor
  as the closed form of its fixed point. Over a finite set the fixed points compose to `Σ_{S-smooth}`, the inverse of the sealed
  `grass S` (by `hasMellin_grass`; not restated here).
* Over all primes the constants `p^{−a}` are not summable for `a ≤ 1`: the composition stops contracting in the strip, and the
  partial products blow up. `2026-11-16_blowup_reader` shows the blow-ups are removable in closed form (the pole by the Ward term,
  the prime powers by `M_P`) and that what remains is the explicit formula's zero sum, reading `β = ½` for the first zeros.
* The door is elementary (at a zero of `ζ` the sequence is `0`); its hypothesis, with `W` the Ward term, is the Bridge's
  `WardConvergence` restricted to the strip, RH-strength. Open: the hypothesis itself. Not in Lean: the Ward term as an entire
  function (`exp(−E₁((s−1) log P))`; Mathlib has no complex `E₁`) and the explicit formula, which the blow-up reading uses.

## `WardBase.lean` (Tom: "can you try to prove something why not", "we have the dimensions that move around the strip converges")
Same namespace; imports `Sections`, `SectionsLevel` (intake build) and the sealed `Def_FoldStep`, `Def_RH_Triangle_FoldOrbits`,
`rungs_definite_iff_zeroFree`, `rh_iff_abscissa`. `sh …/test.sh WardBase` (`WardBase.out`): no errors, no warnings, no `sorry`;
every theorem on `[propext, Classical.choice, Quot.sound]`. (`partialDet` is defined in both files, so the two are not imported
together; a merge keeps one.)

| name | statement |
|---|---|
| `wardInt P s`, `ward P s` | `∫_P^∞ u^{−s}/log u du` and `exp(−wardInt)`: the Ward factor `exp(li(P^{1−s}))` in its `Re s > 1` form |
| `euler_part_tendsto` | `Re s > 1`: `ζ(s)·∏_{p≤P}(1 − p^{−s}) → 1` (Mathlib's `riemannZeta_eulerProduct`) |
| `wardInt_tendsto_zero` | `Re s > 1`: `‖wardInt P s‖ ≤ P^{1−σ}/(σ − 1)` for `P ≥ 3`, so `→ 0` |
| **`ward_tendsto_of_one_lt_re`** | **Ward convergence at the top rung:** `Re s > 1`: `ζ(s)·∏_{p≤P}(1 − p^{−s})·exp(li(P^{1−s})) → 1`, with the actual Ward factor |
| `zeroFreeAbove_of_corrected_tendsto` | any correction with `ζ·∏·W → 1` on `θ < Re s < 1` gives the sealed `ZeroFreeAbove θ` |
| **`rungs_of_corrected_tendsto`** | `θ ≥ ½`: the same gives `RungDefinite D` for every `D ∈ (4θ, 4]` (through the sealed `rungs_definite_iff_zeroFree`) |
| **`riemannHypothesis_of_ward_convergence`** | the Ward door (2026-11-19): the input of `riemannHypothesis_of_corrected_tendsto` (`ζ·∏·W → 1` on `½ < Re s < 1`) gives RH through the rungs, `rungs_of_corrected_tendsto` at `θ = ½` and the frozen `rh_of_rungDefinite`; same input, the fold route's door in place of `riemann_hypothesis_of_zeta_ne_zero` |

The rung ladder in Ward coordinates: rung `D` is Ward convergence down to `Re s = D/4`. Proved: the top (`D = 4`, `Re s > 1`), with
the true counterterm. Open: every rung `D < 4`, i.e. Ward convergence on `Re s > θ` for some `θ < 1`, which is a zero-free
vertical half-plane, not known for any `θ < 1`. The next step down, the line `Re s = 1` (`t ≠ 0`), is true (prime number theorem
strength) and not at the pin.

## `WardLine.lean` (Tom: "Yes, the line Re s = 1", "yes cite it and prove the rest")
Namespace `RH.BlowupReader.Line`; imports `Sections`, `SectionsLevel` (intake build). Written by an Opus agent in this session
to a fixed plan, read end to end and recompiled here: `sh …/test.sh WardLine` (`WardLine.out`): no errors, no warnings, no
`sorry`; all 29 theorems on `[propext, Classical.choice, Quot.sound]`.

The cited input, a hypothesis of each theorem that uses it (not proved here):
`PNTError : ∃ C, ∀ x ≥ 3, |θ(x) − x| ≤ C·x/log²x` (Mathlib's `Chebyshev.theta`; de la Vallée Poussin 1899).

| name | statement |
|---|---|
| `prime_sum_abel` | Abel summation (Mathlib's `sum_mul_eq_sub_sub_integral_mul'`): `∑_{P<p≤Q} p^{−s} = wt(Q)θ(Q) − wt(P)θ(P) − ∫_P^Q wt′θ`, `wt = u^{−s}/log u` |
| `main_identity`, `main_bound` | the main term by parts against `u^{−s}`: `‖1 − s‖ · ‖main‖ ≤ 3/log P` (the oscillation of the line) |
| **`prime_tail_bound`** | `PNTError`, `t ≠ 0`: `‖∑_{P<p≤Q} p^{−s}‖ ≤ K/log P` for all `3 ≤ P ≤ Q`, `Im s = t`, `1 ≤ Re s ≤ 2`; `K = 3/|t| + 2C + (|t| + 3)C` |
| `log_tail_sub_le` | the `k ≥ 2` part of `log(1 − p^{−s})⁻¹` over `P < p ≤ Q` is `≤ 1/P` |
| `euler_bound_right` | `1 < Re s ≤ 2`, `δ = K/log P + 1/P ≤ 1`: `‖ζ(s)·partialDet P s − 1‖ ≤ 2δ` (limit in `Q` of Mathlib's Euler product) |
| `euler_bound_line` | the same `2δ` at `s = 1 + it`, by continuity of `ζ` off `s = 1` (`σ → 1⁺`) |
| **`euler_line_tendsto`** | `PNTError`, `t ≠ 0`: `ζ(1 + it)·∏_{p≤P}(1 − p^{−1−it}) → 1` |
| **`corrected_line_tendsto`** | the same with any `W P (1 + it) → 1` multiplied in (the Ward factor `exp(li(P^{−it}))` among them) |

Reading: the line `Re s = 1` is the edge of the top rung, true at prime-number-theorem strength, here from one cited classical
estimate. It moves no rung below 4. Not proved: that the line Ward factor `exp(li(P^{−it}))` itself tends to `1` (`li(P^{−it}) =
−E₁(it log P) → 0`; it needs the improper integral, which Lean's Bochner integral does not give on this line).

## `VinogradovKorobov.lean` (Tom: "do option 2 vinogradov korobov and try")
Namespace `RH.BlowupReader.VK`; imports Mathlib only. `sh …/test.sh VinogradovKorobov` (`VinogradovKorobov.out`): no errors, no
warnings, no `sorry`; every theorem on `[propext, Classical.choice, Quot.sound]`. The proof of Vinogradov–Korobov (exponential sums)
is not formalised; the region is cited.

| name | statement |
|---|---|
| `vkWidth t` | `η(t) = 1/(57.54 (log t)^{2/3}(log log t)^{1/3})` |
| `VKRegion` | cited (Ford 2002): `ζ(σ + it) ≠ 0` for `|t| ≥ 3`, `σ ≥ 1 − η(|t|)` |
| `ZeroFreeBand θ T₀ T` | no zero with `Re s > θ`, `T₀ ≤ |Im s| ≤ T` |
| `vkWidth_anti` | `3 ≤ t ≤ T ⇒ η(T) ≤ η(t)` |
| **`zeroFreeBand_of_VK`** | `VKRegion ⇒ ZeroFreeBand (1 − η(T)) 3 T` for every `T`: rung `4(1 − η(T))` up to height `T` |
| **`vkWidth_tendsto_zero`** | `η(T) → 0`: the bands contain no fixed strip |
| `exists_height_width_lt` | every `ε > 0` has a height `T ≥ 3` with `η(T) < ε` |

Numbers (by hand, `η(T)` and the rung `4(1 − η(T))` up to `T`): `T = 10³`: `0.00385`, `3.9846`; `10¹²`: `0.00127`, `3.9949`;
`10¹⁰⁰`: `0.00026`, `3.9989`. The frontier: below rung 4 by `4η(T)` up to each height, the margin shrinking to `0`; a fixed rung
below 4 at every height is the sealed `foldStepAt_four_iff_uniform`, the quasi-Riemann hypothesis.

## In the tree (2026-12-16)

`WardBase.lean` moved raw to `Vendor/Whole/Nov16/BlowupReader/WardBase.lean`. Its `partialDet` is `PrimeFixedPoint`'s (`RH.BlowupReader.partialDet`), so its namespace is nested one level, `RH.BlowupReader.WardBase`; the `namespace`, `end` and six `#print axioms` lines carry a `-- MOVE:` mark. Axioms: `Axioms.lean` → `axioms.out`. Record: `intake/raw/plans_move_2026-12-16/` (Tom: "yeah move evreything into the tree all the good stuff is sitting in intake").
