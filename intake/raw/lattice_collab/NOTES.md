# seth-schultz/lattice-collab, branch `seth-gh-2026-10-31` — read against the DAG, 2026-11-08

Tom: "can you look at https://github.com/seth-schultz/lattice-collab and see if anything we need", "might be a new branch".
Private repository (Seth Schultz; "Physics collaboration with lattice-defect"). `main`, `lattice-files`, `seth-files` carry
only the credential-scanning setup (last commits 2026-10-18 / 2026-11-03); the work is on `seth-gh-2026-10-31`, last commit
`441078a29e7dec237258308038412db62ea40ca9` (2026-11-09 00:12 UTC, "Prove conditional RH bridge from one fixed sign of
projected reader", V305; first copied at `bf2ab0ad`, V304, and refreshed, Tom: "Yes, update intake").
`src/` is a sparse copy of that commit: every `.lean` and `.md`, the root `lakefile.toml`, `lean-toolchain`,
`lake-manifest.json` and `research/current/` (1476 files, each checked against the commit's git blob hash; logs, JSON
receipts and binaries are not copied; `TREE_seth-gh-2026-10-31.tsv` lists every file of the commit with its size, 6215). Project `DesertRH`, Lean v4.28,
Mathlib `8f9d9cff` (the thesis's own pin, not ours). Intake only: nothing here is in the DAG.

## What it is

A separate RH programme ("prove Mathlib's RH through the desert/subdimension objects", `research/current/STATE.json`,
`docs/proof-map.md`), now at V304. Its open inputs are subpower bounds on prime sums: `TwoWidthBound` (V265: for every
`ε > 0`, `|detBlk x 2| + |detBlk x 4| ≤ C·x^ε`, `detBlk` a 2×2 determinant of block sums of `n^{−1/2}`, `1/n` against
`f = Λ − 1` on `[x, w x)`) and `ProjectedTwoWidthBound` (V298, the projected readers `D̃ x 2 f`, `D̃ x 4 f`). Both are proved
to imply Mathlib `RiemannHypothesis`; both are open. The rest is unconditional machinery around them and an E8 octavian
algebra.

## Read against our open statements and door hypotheses

- **Nothing in it closes or discharges any of our 8 open statements.** It has no Weil form, window, digamma, Sonin space,
  prolate or interlacing theory (0 Lean files each), and no `LFunction`; so no link to `widen_core`, the CC skeleton,
  `goldenRH`, the rung or photon inputs.
- **No door hypothesis of ours is about prime sums or octavians** (a pattern search over the hypotheses of every door and open
  node in `dag/routes.jsonl` for `vonMangoldt`, `Λ`, Möbius, partial sums of `riemannZeta`, octavian objects finds none), so
  their unconditional bounds discharge nothing in the DAG.
- **The one existing link:** our sealed `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` is their
  `formal/modern/OriginalMellinRH.lean` (ported 2026-11-01 from their commit `b243683b`; the current file differs from our copy
  only by the v4.28 → v4.33.1 drift fixes and the namespace). Their V265 `riemannHypothesis_of_twoWidthBound` goes through that
  same door at `t = 0` (`cutoff_recovery`, `psum_symTwist_zero`), and V298 through it as well. So both of their open inputs are
  new upstream inputs for a door we already have: new routes, each RH-strength, not a closure.

## New to us (none of these names is in `dag/routes.jsonl` or `Vendor/`)

| item | file | kind |
|---|---|---|
| `riemannHypothesis_of_twoWidthBound` | `research/candidates/v265-determinant-rh-bridge/DeterminantRHBridge.lean` | door, input `TwoWidthBound` |
| `riemannHypothesis_of_projectedTwoWidthBound` | `research/candidates/v298-projected-reader-r1/ProjectedRH.lean` | door, input `ProjectedTwoWidthBound` |
| `riemannHypothesis_of_multiplier_continuations` | `…/v298-projected-reader-r1/ProjectedHolomorphicRH.lean` | door: analytic multipliers `M_i` covering `Re s > ½` with `M_i·(L(Λ, s) − ζ(s))` continuing ⇒ RH |
| 11 further doors (`compTarget`, `speedTarget`, `slackTarget`, `swingTarget`, `tendstoLocallyUniformlyOn`, `primeVelocity_tendsto`, `ETC`, `eulerTimeCrystal`, `xi_wall`, `heightDefect_lt_two`) | `formal/legacy/Generations/` | doors, RH-strength inputs |
| `abs_sum_vonMangoldt_sub_one_div_le` | `…/v265-determinant-rh-bridge/MertensNormalization.lean` | `|Σ_{n≤N}(Λ(n) − 1)/n| ≤ log 4 + 4` (Mertens; Mathlib at either pin has none) |
| V295, V298 combined bounds | `…/v295-full-convolution-bound/`, `…/v298-projected-reader-r1/ProjectedCombined.lean` | reader + lower-column sum `≤ 630(1 + log 4x)²`, `≤ 13·C₀(1 + log 4x)`, unconditional |
| `window_rigidity` (V271) | `research/candidates/v271-*` | on a window of ratio ≥ 6, positivity, `g ≤ log`, and the divisor law force `g = Λ` |
| `localization_bound` (V275), `mixedCell_boundary_bound` (V252), `pairExcess_re_le` (V247) | `research/candidates/…` | explicit prime-sum and kernel estimates |
| octavian carry results V224–V235 (`carry_eigenvector`, `tau_three_digits`, `carry_blindness`, …) | `research/candidates/v2xx-*` | E8 octavian algebra; our `Vendor/Nov01/Octavians.lean` predates them |

## Tested at our pin (Tom: "Yes, test it")

`pin/V265AtPin.lean`: `MertensNormalization.lean` (lines 2-174) then `DeterminantRHBridge.lean` (lines 4-644), both read end to
end, with the two local imports replaced by our frozen `Theorems.Thm_RH_Collab_Mellin_riemannHypothesis_of_twisted_bound` and
`Generations.` → `RH.Collab.Mellin.` (our port's namespace; `vonM`, `psum`, `twist`, `symTwist` are character-for-character the
same). One drift fix, the only other change: `simp only at h` in `abs_sum_Ico_le` (source `DeterminantRHBridge.lean:341`)
removed. At v4.33.1 `Finset.sum_Ico_consecutive` is already beta-reduced, so the step is a no-op and a no-progress `simp` is an
error; the first compile failed there and nowhere else. `lake env lean`: no errors (51 theorems/lemmas; output in
`pin/V265AtPin.out`); `#print axioms`:

- `DesertTargetAudit.V265.abs_sum_vonMangoldt_sub_one_div_le_explicit` (`|Σ_{n≤N}(Λ(n) − 1)/n| ≤ log 4 + 4`):
  `[propext, Classical.choice, Quot.sound]`;
- `DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound` (`TwoWidthBound → RiemannHypothesis`, through our sealed door
  at `t = 0`): `[propext, Classical.choice, Quot.sound]`.

So Seth's `TwoWidthBound` is an input to our DAG's sealed door: a new route, its input open and RH-strength, not a closure.

## His window, read by our Weil form (Tom: "stop lets bring in his window and see")

`pin/SethWindow.lean` (4 theorems; `lake env lean`, no errors; `#print axioms` `[propext, Classical.choice, Quot.sound]` for both
headline theorems). His two definitions are copied verbatim: `DesertTransfer.gateWeight X n = Λ(n) n^{-1/2} (1 − log n/log X)`
(`formal/modern/OriginalDeterministicTransfer.lean:60-62`) and `DesertOctavian.originalMangoldtGate X t = Σ_{2≤n≤X}
gateWeight X n · cos(t log n)` (`formal/modern/ActualGate.lean:28-30`). His window is the taper of `DesertRoot.taperedClock`
(`RectangularReadout.lean:78-80`). On our log line the taper `1 − u/log X` is the autocorrelation of a box of width `log X`, so
his window is `boxWave X t w = (log X)^{-1/2} cos(t w)` on `|w| ≤ (log X)/2`, 0 outside.

- `autocorr_boxWave`: for `X > 1`, `t ≠ 0`, `0 ≤ u ≤ log X`,
  `A(u) = (1 − u/log X) cos(t u)/2 + sin(t(log X − u))/(2 t log X)`.
- `two_primeComb_boxWave`: `2 · primeComb X (boxWave X t) = originalMangoldtGate X t + Σ_{n≤X} Λ(n) n^{-1/2} sin(t log(X/n))/(t log X)`.

So his gate is exactly the prime side of our Weil form `weilForm X` on his window, up to an edge sum of size at most
`Σ_{n≤X} Λ(n) n^{-1/2}/(|t| log X)`, which is small at large height. `boxWave` is not smooth, so it is not an `IsWindow` and
`PFLevel` says nothing about it directly. Reading (not proved here): `∫ boxWave² → 1/2` and its archimedean term tends to
`k(t)/2 ≈ ½ log(t/2π)`, his constant, so his desert bound `G ≤ ½ log(t/2π) + O(1)` reads as `weilForm X (boxWave X t) ≥ −O(1)`
at high frequency.

## The archimedean half, on our smooth windows (Tom: "Yes, prove it", "Smooth windows")

`pin/SethWindowArch.lean` (32 theorems; `lake env lean`, no errors; output in `pin/SethWindowArch.out`). Headline,
`#print axioms` `[propext, Classical.choice, Quot.sound]`:

- `arch_wave_tendsto`: for every window `φ` of level `x` (`IsWindow x φ`) and `g_t(w) = φ(w) cos(t w)` (Seth's wave on our
  window; again a window, `wave_window`),
  `(1/π) ∫₀^∞ ĝ_t(τ)² k(τ) dτ − ½ log(t/2π) ∫ φ² → 0` as `t → ∞`.

So `½ log(t/2π)` is our archimedean kernel on his wave, with weight `∫ φ²`. Route: the sealed Lévy form
`RH.Thesis.LevyEnergy.arch_eq_levy`; `A_{g_t}(u) = cos(tu) A_φ(u)/2 + osc_t(u)/2` (`autocorr_wave`); the sealed series
`k(t) = k(0) + Σ termK n t` with `termK n t = ∫ 2e^{−(2n+½)u}(1 − cos tu)` (vendored `archKernel_series`, sealed
`termK_eq_integral`), so `arch(g_t) − (S/2) k(t) = k(0) osc_t(0)/2 + Σ_n r_n(t)` exactly; `|r_n(t)| ≤ 8 K ∫|φ| /(2n+½)²`
uniformly in `t` (`rn_bound`, from Lipschitz bounds `autocorr_lip`, `osc_lip`); each `r_n(t) → 0` (`rn_tendsto`: Mathlib's
Riemann–Lebesgue lemma in cosine form, `rl_cos`, and dominated convergence); Tannery's theorem
(`tendsto_tsum_of_dominated_convergence`); then the sealed `RH.BerryKeating.Density.archKernel_sub_log_tendsto`.

His exact box is the sharp-edged limit of these windows and is not covered by this file. Correction (Tom: "we have it at
our pin.. just maybe different name", "everytime you say we lack it in mathlib we have it just look"): an earlier version of
this note said the box needs an L¹/L² Fourier agreement Mathlib lacks. Wrong: the box needs only Fourier inversion for its
autocorrelation, which is continuous and integrable with integrable transform `ĝ²`, and the pin has the tools:
`Continuous.fourierInv_fourier_eq` (`Analysis/Fourier/Inversion.lean`), `fourier_mul_convolution_eq` /
`fourier_bilin_convolution_eq` (`Analysis/Fourier/Convolution.lean`), and Parseval for integrable functions,
`VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip` (`Analysis/Fourier/FourierTransform.lean`). Not yet applied to the box.

**Both halves together** (Tom: "Yes, combine them"), same file:

- `two_primeComb_wave`: `2 · primeComb x (φ·cos(t·)) = G_φ(x, t) + Σ_{n≤x} Λ(n) n^{-1/2} osc_t(log n)`, with
  `G_φ(x, t) = Σ_{n≤x} Λ(n) n^{-1/2} A_φ(log n) cos(t log n)`, Seth's gate with our window's taper `A_φ(log n)` (his taper
  `1 − log n/log x` is `A_φ` for the box normalised to `∫ φ² = 1`, `SethWindow.autocorr_boxWave`).
- `poleMoment_wave_tendsto`: the pole moment of `φ·cos(t·)` tends to 0.
- **`weilForm_wave_tendsto`**: for every window `φ` of level `x`,
  `weilForm x (φ·cos(t·)) − (½ log(t/2π) ∫ φ² − G_φ(x, t)) → 0` as `t → ∞`.

`#print axioms` for `arch_wave_tendsto`, `two_primeComb_wave`, `weilForm_wave_tendsto`: `[propext, Classical.choice, Quot.sound]`.
So on our windows, Seth's desert bound `G ≤ ½ log(t/2π) + O(1)` is the statement that our Weil form on his wave is bounded below
at large height.

## His exact window, both halves (Tom: "YOU NEED TO DO THINGS PROPERLY and NOT TAKE SHORTCUTS")

`pin/SethWindow.lean` (52 theorems; `lake env lean`, no errors; output in `pin/SethWindow.out`; every `#print axioms`
`[propext, Classical.choice, Quot.sound]`). The box is not smooth, so the sealed window machinery does not apply to it; the
proof rebuilds each input for the box from Mathlib at the pin:

- `autocorr_boxWave_closed`: `A(u) = Φ(min(|u|, L))` for every `u`, `Φ(v) = (1 − v/L) cos(tv)/2 + sin(t(L − v))/(2tL)`,
  `L = log X`; so `A` is continuous (`continuous_autocorr_boxWave`).
- `autocorr_eq_spectral_even` (any even integrable `g` with continuous `A_g` and integrable `ĝ²`):
  `A_g(u) = (1/π) ∫₀^∞ ĝ(τ)² cos(τu) dτ`, from `Real.fourier_mul_convolution_eq` (`𝓕(g ⋆ g) = (𝓕 g)²`, `conv_eq_autocorr`),
  `fourier_even` (`𝓕 g(ξ) = ĝ(2πξ)`) and `MeasureTheory.Integrable.fourierInv_fourier_eq`.
- `cosTransform_boxWave`: `ĝ(τ) = (log X)^{-1/2}/2 · (I(τ − t) + I(τ + t))`, `I(ν) = ∫_{−L/2}^{L/2} cos(νw) dw`, with
  `|I| ≤ L`, `|ν I(ν)| ≤ 2`; hence `ĝ² ≤ M((1 + (τ − t)²)⁻¹ + (1 + (τ + t)²)⁻¹)` and `ĝ²` integrable.
- `abs_archKernel_le`: `|k(τ)| ≤ |k(0)| + |k(3)| + 6 + 2√τ` (sealed `archKernel_mono`, `archKernel_le_log_sharp`);
  `integrableOn_cosTransform_boxWave_sq_arch`: `ĝ² k` integrable on `(0, ∞)` (Peetre's inequality, `τ^{−3/2}` tail).
- `arch_eq_levy_of`: the Lévy form `(1/π)∫ĝ²k = k(0)∫g² + E(g)` from integrability, continuity, Plancherel and
  Wiener–Khinchin (the vendored `pairing_term`/`arch_eq_levy` proofs, window lemmas replaced by hypotheses);
  `arch_eq_levy_box` for the box.
- `remB_eq`, `abs_remB_le`: the remainder `A(0) − A(u) − ½(1 − cos tu) = ½ cos(tu) min(u, L)/L + (sin tL − sin t(L − min(u, L)))/(2tL)`,
  `|·| ≤ u/L` for `t > 0`; `rnB_bound` (`8/(L(2n+½)²)`), `rnB_tendsto` (Riemann–Lebesgue and a `1/(tL)` squeeze).
- **`arch_box_tendsto`**: `(1/π)∫₀^∞ ĝ_t(τ)² k(τ) dτ − ½ log(t/2π) → 0` on `boxWave X t`, `X > 1`.
- `poleMoment_boxWave_tendsto`, `edge_tendsto`, and with `two_primeComb_boxWave`:
  **`weilForm_box_tendsto`**: `weilForm X (boxWave X t) − (½ log(t/2π) − originalMangoldtGate X t) → 0` as `t → ∞`.

So Seth's gate, with his taper, his window and his constant `½ log(t/2π)`, is our truncated Weil form on his box wave up to
`o(1)` at large height; his desert bound `G(X, t) ≤ ½ log(t/2π) + O(1)` is the statement that `weilForm X (boxWave X t)` is
bounded below at large height.

## His desert bound where our sealed UV dominance reaches (Tom: "can we use that to solve RH", "don't we have that peice in our stuff")

`pin/SethWindow.lean` (54 theorems; `lake env lean`, no errors; standard axioms):

- `abs_gate_le`: `|G(X, t)| ≤ S_X = Σ_{n≤X} Λ(n)/√n` (his taper lies in `[0, 1]`).
- **`desert_bound_of_uv`**: for `X > 1` and `t ≥ 2π e^{1 + 2 S_X}`, `G(X, t) ≤ ½ log(t/2π) + 17/(2t)`, from the sealed
  `RH.Plans.DigammaFix.ArchLogSharp.uv_dominance_sharp` (`|P| ≤ S`, `τ ≥ 2π e^{1+2S}` ⇒ `2P ≤ k(τ)`) and `archKernel_le_log_sharp`.

`S_X ≈ 2√X`, so this is his desert bound for `X` up to about `(log t)²/16`, i.e. his exponent `a < 2`, unconditionally and
without the box identity. The rest is the low-frequency part, and the DAG already has it exactly: `RH.Bet.photonFree_iff_S3`
(photon-free positivity, hence RH, iff the infrared compensation `S3 x (Tcut x)` at every level), `RH.Bet.S3_iff_pfAt`, and the
sealed negative `RH.Bet.bet_S2_fails` (the uncertainty-principle form `LeakAt` of that compensation fails for every
`x ≥ e^8` at large cuts). So the piece that would close RH is not in the DAG; it is `S3` itself, and its simplest form is refuted.

## V305, the commit after V304 (`441078a2`; Tom: "can you see what seth has been up to is he getting close", "Yes, update intake")

The only commit on the branch since `bf2ab0ad`. New sources, read end to end:
`research/candidates/v305-one-sided-projected-rh-bridge/` `OneSidedProjectedMellin.lean`, `NonnegativeMellinBoundary.lean`,
`RealZetaNonvanishing.lean`, `OneSidedProjectedRH.lean`, `V305Audit.lean`, `review/ExpectedSurface.lean`,
`review/ExpectedAudit.lean` (the `review/preflight-initial/` copies are byte-identical), and the unit's ten `.md` files.

- **Statement** (`OneSidedProjectedRH.lean:492`): `riemannHypothesis_of_oneSidedProjectedTwoWidthBound (sigma : ℝ)
  (hsigma : sigma = 1 ∨ sigma = -1) (h : OneSidedProjectedTwoWidthBound sigma) : RiemannHypothesis`, with
  `OneSidedProjectedTwoWidthBound sigma := ∀ ε > 0, ∃ C X0, 0 ≤ C ∧ 256 ≤ X0 ∧ ∀ x ≥ X0, ∀ w, (w = 2 ∨ w = 4) →
  sigma * V298.Dtilde x w V282.f ≤ C * x ^ ε` (`OneSidedProjectedMellin.lean:18-21`), `f = Λ − 1`. The premise is open; it is
  V298's `ProjectedTwoWidthBound` with one sign instead of the absolute value.
- **Route**: Landau's argument for Mellin transforms of nonnegative functions. `oneSided_Y_bound` moves the bound from `D̃` to the
  continuum reader `Y` (proved `|D̃ − Y| ≤ 16 C_κ`); `oneSidedTail = 1_{x ≥ A}(C x^ε − σ Y)` is nonnegative; with
  `P(s) = (s − b) ζ_reg(s)` and an entire `Q`, `P · tailMellin h = Q` on `Re s > 2` (`oneSided_entire_relation`);
  `nonnegative_mellin_integrable_of_entire_relation` (`NonnegativeMellinBoundary.lean:508`; `import Mathlib` only: real abscissa,
  identity theorem, Taylor coefficients are nonnegative log-moments, Tonelli) pushes convergence down to `Re s > b` because
  `P(r) ≠ 0` for real `r > b` (`zetaReg_ne_zero_of_pos_real`, paired eta series); `σ² = 1` recovers `Y`; holomorphy on
  `Re s > ½` then enters V298's door `riemannHypothesis_of_multiplier_continuations`.
- **Against the DAG**: nothing closes or discharges any of our open statements or door hypotheses (no door of ours takes a
  prime-sum hypothesis; `RH.Stitch.TransferStep.widen_core` untouched). Its door, V298's `riemannHypothesis_of_multiplier_continuations`,
  is not in `dag/routes.jsonl` (listed as new above). Reading, not proved here: RH implies the premise (under RH
  `Σ_{n≤x}(Λ(n) − 1) = O(√x log² x)`, `κ` has bounded variation on `[1, w]`, so `Y = O(log² x)`), so the premise is RH-strength.
- **New to us**: `nonnegative_mellin_integrable_of_entire_relation` and `differentiableOn_tailMellin_of_integrable` (general,
  Mathlib-only; our `Landau` hits are the Borel–Carathéodory lemma, a different statement). **Already ours**:
  `zetaReg_ne_zero_of_pos_real` is our sealed `RH.Shot.riemannZeta_ne_zero_of_real` (`0 < σ < 1`) plus `σ ≥ 1`.
- **Their evidence** (not rebuilt here): 44 targets rebuilt by a separate reviewer agent, 108 + 51 constants on
  `[propext, Classical.choice, Quot.sound]` (`review/REVIEW.md`); the only check run on GitHub for `441078a2` is the secret
  scan. Authorship as recorded in `research/current/HANDOFF.md`: Claude (`NonnegativeMellinBoundary`, composition draft),
  Antigravity (`RealZetaNonvanishing`), Codex (`OneSidedProjectedMellin`, integration). Not tested at our pin.
- **Their next step** (`research/current/NEXT_TASK.md`): "propose one independent arithmetic law" for the signed reader, i.e.
  no candidate for the premise yet.
