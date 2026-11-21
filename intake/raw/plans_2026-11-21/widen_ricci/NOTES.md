# widen_ricci (2026-11-21): the widening step as a Ricci flow with the primes held rigid

Tom: "widen core is the dilation under compression", "its when time start getting dilated and the coupling dies the
coordination lowers", "but its relativity.. the ricci flow is the what we spectral gemoetrically", "Yes, build it".

`WidenRicci.lean` (namespace `RH.WidenRicci`) is built with `sh intake/raw/plans_2026-11-21/widen_ricci/build.sh` (3 s) against
the built modules `Theorems.Thm_RH_Hammer_WidenHammer_weilForm_step_eq` and `Definitions.Def_RH_Widen_WidenHammer`. It has
nine theorems, none with a `sorry`, each on `[propext, Classical.choice, Quot.sound]` (`WidenRicci.out`).

## Already in the record

- `RH.Hammer.WidenHammer.weilForm_step_eq`, `weilForm_dilate`, `widen_iff_dilation`: the widening step is a dilation of
  log-time by `λ = log(n+1)/log n` acting on the compressed window `h = g(λ·)`.
- `arch_drop`: `k(u/λ) ≤ k(u)` for `λ ≥ 1`. The archimedean coupling weakens under the dilation.
- `RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx`: a door from a positive family contracting at a positive
  Ricci-time rate.
- `RH.RicciHorth`: the flow on each Brandt level.
- Negative tests of the flow against ζ: `2026-10-29_flow_entropy`, `2026-10-31_ricci_levels`.

## What this file adds

- **The dilation.** `stepDilation n = λ_n`, with `one_lt_stepDilation` and `stepDilation_pos`.
  `prod_stepDilation`: the steps multiply to the whole path, `∏_{3 ≤ k < N} λ_k = log N / log 3`. Each step's dilation tends
  to 1 (`λ_n − 1 ≈ 1/(n log n)`), but the total is exact.
- **The window.**
  - `isWindow_compress`: `h = g(λ_n ·)` is a level-`n` window, the domain of photon-free positivity at level `n`.
  - `moment_compress_eq_zero`: `poleMoment g = 0` gives `∫ h(u) e^{−λu/2} du = 0`, so the photon's leg of `h` vanishes at
    the flowed rate `λ`, not at rate 1.
- **The Ricci flow.** On a hyperbolic surface the flow is `g(t) = (1 + 2t)·g₀`, which divides each Laplace eigenvalue by
  `1 + 2t`.
  - `ricciTime λ = (λ² − 1)/2` (`one_add_two_ricciTime`).
  - `ricciEigen_dilation`: `(¼ + u²)/(1 + 2t) = 1/(4λ²) + (u/λ)²`.
  - `ricciTime_step_pos`: each step is a positive time.
  - `ricciTime_path`: the path from level 3 to `N` is the time with `1 + 2T = (log N / log 3)²`.
- **The photon's leg.** `poleOp_dilate`: on `h(·/λ)`, the operator `−d²/dw² + ¼` equals `λ⁻²(−d²/du² + ¼) + (1 − λ⁻²)/4`,
  read at `u = w/λ`. The dilation is the Ricci-flowed operator plus the mass `(1 − λ⁻²)/4`, the mass that moves the photon's
  leg to rate `λ`.
- **The step at Ricci time.**
  - `weilForm_step_ricci`: `W_n(g) = λ·((1/π) ∫ ĥ(u)² k(u/√(1 + 2t)) du − 2 combAt λ (n+1) h)` at `t = ricciTime λ_n`.
  - `widen_iff_ricci`: the widening step at level `n` holds exactly when that bracket is nonnegative on every
    level-`(n+1)` window with zero pole moment.

## The reading

In the compressed frame the archimedean kernel is read at the flowed spectral parameter `u/√(1 + 2t)`. That is the metric
flowing, and `arch_drop` says it weakens ("the coupling dies"). The primes keep their weights `Λ(m) m^{−½}` and sit at
`log m / λ`, closer together in the window ("the coordination lowers"). A flow of everything, primes included, would only
rescale the form. The open input is the defect between the flowed metric and the rigid primes, at time `ricciTime λ_n` for
every `n ≥ 3`. It is the live path's `widen_core_ge_three`, as strong as RH (`RH.Hammer.WidenHammer.DilationStep`).

## Route

The door is `widen_iff_ricci`. It restates the live path's widening step (`RH.Stitch.riemannHypothesis_of_widen_core` through
`RH.Hammer.WidenHammer.widen_iff_dilation`) at Ricci time. What it still needs is the bracket's sign, the open
`widen_core_ge_three`. The Ricci-scaling door is joined in `FlowedPrimes.lean` (next section).

## FlowedPrimes.lean: the Ricci-scaling door on the flow from the flowed primes

Tom: "Yes, build it". `FlowedPrimes.lean` (same namespace) imports `WidenRicci` (compiled by `build.sh` to
`.lake/widen_ricci_scratch/WidenRicci.olean`) and the record's `RH.Thesis.BanachWiden` door. It has six theorems, none with a
`sorry`, each on `[propext, Classical.choice, Quot.sound]` (`FlowedPrimes.out`).

- **Any family.** `widen_of_ricciScaling`: for any family `Q`, the door's two hypotheses (`hpos`: `Q n k g ≥ 0` at every `k`
  given photon-free positivity at `n`; `hscale`: the distance to `W_n(g)` contracts by `e^{−Δ_k}`, `Δ_k ≥ δ > 0`) give the
  widening step at every `n ≥ 2` with photon-free positivity at `n`. The distance contracts to 0
  (`contraction_of_ricciScaling`), so `W_n(g)` is a limit of nonnegative numbers. The door can never be weaker than the step.
- **The flowed primes.** `flowedStart φ n g` is the level-`n` form of the compressed window `h = g(λ_n ·)` with its photon leg
  removed along a level-`n` window `φ n` (`poleMoment (φ n) ≠ 0`). Every part is flowed together: the primes at `log m` in
  the compressed frame, the kernel at `u`. `flowedStart_nonneg`: it is nonnegative under photon-free positivity at level `n`
  (with `integrable_pole`, the photon leg of a window is integrable).
- **The flow.** `flowFamily Q0 n k g = W_n(g) + e^{−k t_n}(Q0 n g − W_n(g))`, `t_n = ricciTime λ_n`, runs along Ricci time from
  the start to the level-`n` form with the primes rigid.
  - `flowFamily_scale`: it meets `hscale` with `Δ_k = t_n`.
  - `flowFamily_pos_iff`: from a nonnegative start it stays nonnegative at every `k` exactly when `W_n(g) ≥ 0`.
- **The door.** `riemannHypothesis_of_flowedPrimes`: the Ricci-scaling door on this flow; its one input is `hpos`.
  `flowedPrimes_input_iff`: that input holds exactly when the widening step holds at every level `n ≥ 2` with photon-free
  positivity at `n`, the live path's open input, no weaker and no stronger.

What it says: the flow from the flowed primes (positive by the level below) to the rigid primes (the step) is a Ricci flow
that the door accepts, and `hscale` is free. The whole content sits at the end of the flow, at `k → ∞`, where the primes are
rigid. The door moves no part of the step to the start; it is a restatement.

## ZeroScaling.lean: relative to the window, the flow moves every zero about the middle ½

Tom: "but alwasy moves towards time... even antimatter moves towards time the nut is just flipped", "compress that time spial
down the frieke involution, the swap the middle is 1/2", "the orbits get schurnk the the pole is just left", "yes", "relatively".

`ZeroScaling.lean` (same namespace) imports `WidenRicci`, the record's explicit formula on windows
(`Vendor.Whole.Nov05.EFBridge`: `weilForm_eq_onLine_add_offLine`, `offLineSum_eq`, `coshPart`, `sinhPart`) and
`Definitions.Def_RH_Thesis_Hadamard` (`XiZeros`, `xiDivisor`; EFBridge's private copies have the same bodies and are matched by
definitional equality). It has twelve theorems, none with a `sorry`, each on `[propext, Classical.choice, Quot.sound]`
(`ZeroScaling.out`).

- **The move.** `scaleAbout λ ρ = ½ + λ(ρ − ½)`.
  - `scaleAbout_re_sub`, `scaleAbout_im`: `δ ↦ λδ`, `γ ↦ λγ`.
  - `scaleAbout_re_eq_half_iff`: on-line zeros stay on the line, off-line zeros stay off.
  - `scaleAbout_swap`: the move commutes with the swap `ρ ↦ 1 − ρ` (functional equation, Fricke), whose fixed line is the
    middle. A zero and its mirror move together, the sign of `δ` flipped.
  - `scaleAbout_mul`: moves compose.
  - `scaleAbout_zero`: compressed all the way, every zero is at `½`, the orbits shrunk.
  - `scaleAbout_one`: the pole `1` moves to `½ + λ/2`, the photon at the flowed rate (as in `moment_compress_eq_zero`).
- **The transforms.** `cosTransform_dilate`, `coshPart_dilate`, `sinhPart_dilate`: the dilated window's transforms at `ρ` are
  `λ` times the window's at `scaleAbout λ ρ`. `isWindow_dilate`: `h(·/λ)` is a window at level `x^λ`.
- **The zero side.** `weilForm_dilate_zeros`: the level-`x^λ` form of `h(·/λ)` is `λ²` times the zero side of `h` with every
  zero `ρ` moved to `scaleAbout λ ρ`. `weilForm_succ_eq_moved` (with `rpow_stepDilation`: `n^{λ_n} = n + 1`): the level-`(n+1)`
  form of a level-`(n+1)` window `g` is `λ_n²` times the zero side of the level-`n` window `g(λ_n ·)` with every zero moved out
  from the middle by `λ_n`.

Relatively: the zeros of `ζ` do not move; the window dilates, and in the window's frame every zero moves about `½`. On-line
zeros only speed up (heights `λγ`). Each off-line pair is pushed outward in both partners (`½ ± λδ`), and its payment
`A² − B²` picks up `B = ∫ h sinh(λδ t) sin(λγ t)`, which grows with `λ` for either sign of `δ`. Read this way the widening step
asks whether the zero side of a level-`n` window stays nonnegative when every zero is moved out from the middle by `λ_n > 1`.
That is open; it is the live path's input.

**The edge term** (Tom: "1/2 the extra term is relative to the chain").
- `autocorr_edge_eq_zero`: a level-`x` window has half-width `log x / 2`, so at the full width `log x` its two halves meet at
  one point, and `A_g(log x) = 0`.
- `primeComb_succ_eq`, `weilForm_succ_eq`: on a level-`(n+1)` window the comb at `n + 1` is the comb at `n`, so
  `W_{n+1}(g) = W_n(g)`. The term for `n + 1` enters only at the next step of the chain.
- `weilForm_eq_moved`: the form the live path asks about, `W_n(g)`, is `λ_n²` times the moved zero side.
- `widen_iff_moved`: the widening step at level `n` holds exactly when the zero side of `g(λ_n ·)`, with every zero moved out
  from the middle by `λ_n`, is nonnegative on every level-`(n+1)` window with zero pole moment. Open.

Twelve theorems in all (`ZeroScaling.out`), none with a `sorry`, standard axioms.

Read against Tom's "that's why − is off the line it's behind the light cone", "because its the lattice has a natural twist":
- The only negative piece of the zero side is `−B²` with `B = ∫ h sinh(λδt) sin(λγt)`. It exists only off the line
  (`sinh(0) = 0`) and is the product of the boost `sinh(λδt)` and the twist `sin(λγt)`. The record has the cone side as
  `RH.LightCone.rh_iff_zeros_confined` and the twist and boost as `RH.CrossThread` (`photon_deficit`, `twisting_pinned`).
- Under the flow the boost grows with `λ` for either sign of `δ`; on the line there is no boost and the payment is
  `ĥ(λγ)² ≥ 0`.
