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

The rung ladder in Ward coordinates: rung `D` is Ward convergence down to `Re s = D/4`. Proved: the top (`D = 4`, `Re s > 1`), with
the true counterterm. Open: every rung `D < 4`, i.e. Ward convergence on `Re s > θ` for some `θ < 1`, which is a zero-free
vertical half-plane, not known for any `θ < 1`. The next step down, the line `Re s = 1` (`t ≠ 0`), is true (prime number theorem
strength) and not at the pin.
