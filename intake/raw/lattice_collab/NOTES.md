# seth-schultz/lattice-collab, branch `seth-gh-2026-10-31` — read against the DAG, 2026-11-08

Tom: "can you look at https://github.com/seth-schultz/lattice-collab and see if anything we need", "might be a new branch".
Private repository (Seth Schultz; "Physics collaboration with lattice-defect"). `main`, `lattice-files`, `seth-files` carry
only the credential-scanning setup (last commits 2026-10-18 / 2026-11-03); the work is on `seth-gh-2026-10-31`, last commit
`0d9c598d97ed884b992c1176bae42e935903e073` (2026-11-14 17:19 UTC, "Prove V319 U3 theta series and S/T transformation
laws", V319; first copied at `bf2ab0ad`, V304; refreshed at `441078a2`, V305, Tom: "Yes, update intake"; refreshed again on
2026-11-15, Tom: "his repo is not updated here so how do you know", "did you want to update it or something", after he
switched the `gh` account to the one that can see the repository; last section below).
`src/` is a sparse copy of that commit: every `.lean`, `.md` and `.toml`, the root `lean-toolchain`,
`lake-manifest.json` and `research/current/` (1577 files, each checked against the commit's git blob hash; logs, JSON
receipts and binaries are not copied; `TREE_seth-gh-2026-10-31.tsv` lists every file of the commit with its size, 6571). Project `DesertRH`, Lean v4.28,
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

## V306–V319, head `0d9c598d` (Tom, 2026-11-15: "seth is asking for help can you see if we have a solution?", "can you test to see maybe a bit more and try and serach a bit more carefully")

18 commits since `441078a2`: V306 Stages A–C (`SC1`), V307–V309 (transfer, column and Möbius-row identities of the projected
reader), V310–V311 (octavian non-principal intersections), V312–V316 (kernel convexity, zones, log-grid identities, shadow
localization), V317–V318 (tie-defect transport, left-Moufang lattice identities), V319 U1 and U3 (E8 shell count, in
progress). 103 files fetched (101 new; `README.md`, `docs/proof-map.md` changed; none removed).

**Read end to end:** `research/candidates/v319-e8-shell-count/SCOPE.md`, `U1/V319Frame.lean`, `U3/V319Theta.lean`;
`research/current/STATE.json`, `NEXT_TASK.md` (both unchanged since V305); `formal/modern/LatticeIntegral.lean:1-30`,
`OctavianTypes.lean`, `ShellFrame.lean:27-65`, `OriginalOctavians24.lean:70-82` and its declaration list (his `octG`,
`oct_gram`, `oct_even`, `oct_unimodular`).
**Not read:** the other 55 `.lean` and 45 `.md` of the 103 fetched files (the Lean and reviews of V306–V318, V319's audits
and reviews, `README.md`, the new `docs/proof-map.md`); `research/current/HANDOFF.md` (unchanged since V305). What is said
here about V306–V309 comes from the map file Tom sent
(`RH_PROOF_MAP.md`, Seth's coordination map; not in his repository), not from their Lean.

**His open inputs are unchanged** (`research/current/STATE.json`; each new unit's report says "V305 … remains open"):
`OneSidedProjectedTwoWidthBound σ` (equivalently his `SC1 σ`), `ProjectedTwoWidthBound`, `TwoWidthBound`, the signed
moving-height bound for `G`/`H` (node S), its implication to RH (node I), the mixed-reader lower bound (node M). Nothing in
the DAG or intake proves any of them: each is RH-strength and our root is open (`widen_core_ge_three`).

### V319: the one place our record supplies what he lists as missing

His target (`SCOPE.md` §1): `(shell n).card = 240 * σ 3 n` for `n ≥ 1` on his octavian shells, "equivalent coefficient form
… from the reviewed `V171.coefficientShellEquiv`: `Nat.card {c : VecZ // latticeN c = n} = 240 * σ 3 n`". His route R1 is
`θ_E8 = ½(θ₂⁸ + θ₃⁸ + θ₄⁸) = E₄` in seven units, estimated 2,400–4,200 Lean lines; U1 (frame bridge, `shell_card_zero`)
and U3 (`θ₂, θ₃, θ₄` and their `S`/`T` laws) are in the repository, U2 and U4–U7 are not. He lists as MISSING at his pin
(Lean 4.28, Mathlib `8f9d9cff`): `Δ = η²⁴` as a weight-12 cusp form with its `S`-law ("hardest"), `S₄ = 0` /
`dim M₄(SL₂ℤ) = 1`, a lattice theta series, multi-dimensional Poisson summation, Jacobi's eight-square count.

- **Sealed in our DAG (unit 29; source `intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean`, `E8Absorption.lean`; compiled
  in `Vendor.Nov02.DLadder`):** `RH.DLadder.rE8_eq`: for `n ≥ 1`, `rE8 n = 240 * σ 3 n`, `rE8 m = Nat.card {v : Fin 8 → ℤ //
  Qi v = 2m}`, `Qi v = vᵀ E₈ v` with Mathlib's `CartanMatrix.E₈`; under it `RH.DLadder.thetaE8MF_eq_E4` (the lattice theta
  function `Σ_{v ∈ ℤ⁸} exp(πiτ Qi v)` as a `ModularForm 𝒮ℒ 4` equals `E₄`) and `hasSum_theta_q`. Also sealed there:
  `RH.DLadder.Four.jacobi_four_squares` (the exact four-square count `8 Σ_{d ∣ n, 4 ∤ d} d`; his V173 has `m ≤ R₄(m)` for
  odd `m`), `Four.card_S_eq` (Hurwitz quaternions of norm `n`: `24 σ(odd part)`), `ZE8_eq_zeta`
  (`Z_{E8}(s) = 240 · 2^{-s} ζ(s) ζ(s − 3)`).
- **In Mathlib at our pin (`0df444a`), absent at his:** `Mathlib/NumberTheory/ModularForms/Discriminant.lean`
  (`ModularForm.discriminant`, `discriminant_S_invariant`, `discriminant_T_invariant`, `discriminant_ne_zero`,
  `exp_isBigO_discriminant`, `CuspForm.discriminant : CuspForm 𝒮ℒ 12`) and `LevelOne/DimensionFormula.lean`
  (`levelOne_weight_four_rank_one`, `sturm_bound_levelOne`, `E₄_qExpansion_coeff_one`): his units U5 and U6.

**Tested at our pin** (`lake env lean`, no errors; every `#print axioms` `[propext, Classical.choice, Quot.sound]`):

- `pin/V319ShellCount.lean` (output `pin/V319ShellCount.out`): his `VecZ` and `latticeN` copied verbatim
  (`OctavianTypes.lean:5`, `LatticeIntegral.lean:7-30`, checked identical by `diff`);
  `two_latticeN_toOct`: `2 · latticeN (toOct v) = Qi v`, `toOct` an integer change of basis with integer inverse `ofOct`
  (`ofOct_toOct`, `toOct_ofOct`; the columns are a simple-root system of his lattice in the Cartan numbering, found by an
  exact enumeration of his 240 norm-1 vectors, and checked in Lean by `ring`);
  **`card_latticeN_eq_240_sigma3`: for `n ≥ 1`, `Nat.card {c : VecZ // latticeN c = n} = 240 * σ 3 n`**, from the sealed
  `rE8_eq`; `card_latticeN_one` (`= 240`). This is his target in the coefficient form his scope states.
- `pin/V319AtPin.lean` (output `pin/V319AtPin.out`): the Mathlib names above resolve; `eq_zero_of_coeff_zero` (a level-one
  form of weight 4 with constant `q`-coefficient 0 is 0: his U6 as stated), `eq_E4_of_coeff_zero`, `coeff_eq_240_sigma3`
  (constant coefficient 1 ⇒ `n`-th coefficient `240 σ₃(n)`: the gate of his U7).
- His `U3/V319Theta.lean` compiles unchanged at our pin (it imports Mathlib only).
- `pin/SethWindow.lean` recompiled on 2026-11-15: no errors, same axioms.

**What is left for his `shell n`.** On his side `(shell n).card = Nat.card (ShellIndex n) = Nat.card (CoefficientShell n)`
by his `V171.coefficientShellEquiv` (`ShellFrame.lean:30`; `CoefficientShell n = {c : VecZ // latticeN c = n}`, the set
in `card_latticeN_eq_240_sigma3`). That step is his Lean at his pin; its chain (`ShellFrame` → `OctavianLattice` → … →
`PhysicalLifts`) is not compiled or ported here. The count itself is proved at our pin (Lean v4.33.1, Mathlib `0df444a`),
not at his: it uses `levelOne_weight_four_rank_one`, which his Mathlib does not have. This closes his V319 target only; it
is structural (his scope: a replacement for a cited count) and moves none of his RH nodes.

`NOTE_FOR_SETH_V319.md` (Tom: "Write the note"): the result, the change of basis, the finish on his side and what he needs
to use it, written for Seth. Checked for it: `intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean` compiles on its own at
our pin (`import Mathlib` only; `lake env lean`, no errors, 2026-11-15).

## Ideas for V305 from our record (Tom, 2026-11-15: "this is 305", "yes seth wants ideas for 305")

V305's open premise, read in his Lean (`v305-one-sided-projected-rh-bridge/OneSidedProjectedMellin.lean:18-21`):
`OneSidedProjectedTwoWidthBound σ`, one fixed sign of the block reader `D̃ x w (Λ − 1)` bounded by `C x^ε` for all large
real `x`, `w = 2, 4`; V306 (`v306-sc1-endpoint/SC1Endpoint.lean:67`, `v306-sc1-flip/SC1Flip.lean:653`) reduces it to
`SC1 σ`, one-sided `x^{1/2+ε}` control of block-relative partial sums of `Λ − 1` with one affine-in-`log` fit removed.
Nothing here proves it. What the record has that is the same kind of object:

- **Our cross pairing is a block reader.** `RH.CrossPairing.weilSB_of_disjoint_kernel` (intake
  `plans_2026-11-13/levinson_step/`, added after our first read of his repository): for a piece `u` left of a piece `v`,
  `B(u, v) = ∫ crossK · X − Σ_n Λ(n) n^{-1/2} X(log n)`, `X` the cross-correlation, `crossK(y) = e^{y/2} − e^{−5y/2}/(1 − e^{−2y})`
  (pole and trivial zeros). With `v` translated by `t` the sum runs over `n ∈ [e^{t−a}, e^{t+b}]`, a block `[x, w x)` with
  `w = e^{a+b}`. Reading, not in Lean: the pole term is `Σ_n n^{-1/2} X(log n)` up to an Euler–Maclaurin error that is
  negligible for smooth `X`, so this is a reader of his `f = Λ − 1` against the smooth kernel `n^{-1/2} X(log n)`.
- **Tested, `pin/SethCrossReader.lean`** (`lake env lean` against `.lake/intake_build`, no errors, standard axioms; output
  `pin/SethCrossReader.out`): `weilS_two_piece`: for `t > a`, `weilS (u + shift t v) = weilS u + weilS v + 2 · (block
  reader)`, the two diagonal values independent of `t`; so a one-sided bound on the reader is a lower bound for the Weil
  form on the two-piece functions `u + shift t v` (the other sign: `u − shift t v`). `weilSB_shift_sq_le`,
  `block_reader_sq_le`: if the stationary form is nonnegative at every length (RH, by `RH.LevinsonEquiv.rh_iff_statPos`),
  `(block reader)² ≤ weilS u · weilS v` for every `t`: bounded uniformly in `x`. Not proved: the V305 direction for these
  kernels (a one-sided bound for two fixed pairs ⇒ RH); his Landau lemma `nonnegative_mellin_integrable_of_entire_relation`
  (`NonnegativeMellinBoundary.lean:508`) is the tool.
- **One sign is one parity sector.** Sealed `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'` (the even sector alone
  gives RH) is our form of "one sign suffices". Measured (`2026-11-13_prime_innovation`, MIXED; with
  `2026-11-04_weil_levinson`, NEG): positivity through lag `log n` pins the weight a point mass at `log n` may carry to an
  interval around `Λ(n) n^{-1/2}`; at all 27 positions the upper end is closed by the even sector and the lower end by
  the odd sector; the half-width falls from `0.30` (`n = 3`) to `3·10⁻⁵` (`n ≈ 20`) at spacing `0.004`.
- **Unconditional base.** `RH.OddSectorTwo.statPos_log_two` (intake): the stationary form is nonnegative on every piece
  of length `≤ log 2`; for such a piece `weilS u` has no prime term (its autocorrelation vanishes beyond `log 2`). Sealed:
  the whole form on even windows at every level `≤ 7/2`.
- **Negatives that match his walls.** A Gram of lattice, Hecke or Brandt vectors gives values of `L`, not the sign
  (`fold_test_v2`, `2026-11-02_u167_wick`, `2026-10-29_fricke_parity_v2`, `2026-11-14_linear_gram`; his V213 wall and
  harmonic-Hecke negative). A positive multiple of the level below does not give the next level
  (`2026-11-14_step_domination_v2`, NEG; his V307/V308 supercritical renormalization). No inequality implying the step
  survived `2026-11-01_widen_budget`. The step is not a pointwise kernel comparison (sealed
  `RH.Hammer.WidenKernelNoGo.widen_step_kernel_fails`).

Every form above is RH-strength; none is a proof. Not read for this: `LIVE_PROOF.md` §8, `dag/triage/`, the V305–V318
Lean beyond the statements cited.

`NOTE_FOR_SETH_V305.md` (Tom: "Write the 305 note"): the ideas above written for Seth, each item marked Lean, measured or
reading.

**Built here (Tom: "can you try it here", "Yes, Riesz door"):** `intake/raw/plans_2026-11-15/one_sided_riesz/`, the
one-sided door for the classical prime sum and its Riesz smoothings: `RH.OneSided.riemannHypothesis_of_oneSided_riesz`
(for any order `k`, `σ · errK k x ≤ C x^(k+½+ε)` for one sign and every `ε` gives RH), using his Landau lemma unchanged.
The bump-kernel form of `pin/SethCrossReader.lean` is not built.

## V320, head `52a85279` (read on GitHub 2026-11-22, not copied; Tom: "what about his more recent stuff on his github")

One commit since `0d9c598d`: V320 (2026-11-21 02:42 UTC), `research/candidates/v320-layer-kernels/`, 54 files, status
`awaiting_review`. Read: `task.json`, `review-codex-20261121/SEMANTIC_REVIEW.md`, the declaration lists of `V320Layers.lean`,
`V320Swing.lean`, `V320Departure.lean`, `V320Carrier.lean` (all `import Mathlib` only); not read: the proofs, the Claude review,
the evidence logs. Content: derivatives in the depth `y` of Riemann–Siegel-type terms `A(τ) cos(θ(τ) − τ log n)` at
`τ = t − iy` (`θ`, `A` arbitrary functions with derivative hypotheses), a layer-0 kernel sign lemma, exact pair-derivative
splits, the swing `k x − arctan x`, phasor covariance identities, a rounding lemma. Its scope: "Model-world building blocks
only; not RH steps". `research/current/STATE.json` and `NEXT_TASK.md` unchanged; his open inputs unchanged. Against the DAG:
nothing closes or discharges an open statement or door hypothesis. Against the outside proof's digest:
`paper/digest_vs_path_2026-11-22.md` §7.

- 2026-12-14 · `src/formal/modern/HurwitzOrder.lean`, `HurwitzDivision.lean`, `HurwitzPrincipal.lean` moved into the tree
  at `Vendor/Whole/Nov08/LatticeCollab/` (`git mv`; imports mapped; at our pin `open scoped Quaternion`, twelve
  projection lemmas and twelve `simp` calls, each marked `-- PORT:`; no statement changed), for the Hurwitz order's `γ`
  at `2` (`RH.CdBalance.gamma_two`, `../plans_2026-12-14/cd_balance/NOTES.md`; Tom: "we should have this"). The intake
  files that import them by bare name (`modern/NormLift.lean`, `HurwitzResidue.lean`, `LabelIdeals.lean`,
  `audits/V172/Inventory.lean`) stay here.

