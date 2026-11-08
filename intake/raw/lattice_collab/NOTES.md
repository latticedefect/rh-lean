# seth-schultz/lattice-collab, branch `seth-gh-2026-10-31` — read against the DAG, 2026-11-08

Tom: "can you look at https://github.com/seth-schultz/lattice-collab and see if anything we need", "might be a new branch".
Private repository (Seth Schultz; "Physics collaboration with lattice-defect"). `main`, `lattice-files`, `seth-files` carry
only the credential-scanning setup (last commits 2026-10-18 / 2026-11-03); the work is on `seth-gh-2026-10-31`, last commit
`bf2ab0ad7704b62da3f9610159157b12a8c3886e` (2026-11-08, "Prove V304 universal unequal-split absolute-cost lower bound").
`src/` is a sparse copy of that commit: every `.lean` and `.md`, the root `lakefile.toml`, `lean-toolchain`,
`lake-manifest.json` and `research/current/` (1456 files; the branch's 2481 logs, 1712 JSON receipts and binaries are not
copied; `TREE_seth-gh-2026-10-31.tsv` lists every file of the commit with its size). Project `DesertRH`, Lean v4.28,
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

Not tested at our pin. The smallest test that would mean something: lay out `MertensNormalization.lean` and
`DeterminantRHBridge.lean` with `Generations` mapped to `RH.Collab.Mellin`, against our sealed twisted-bound door, and check that
`TwoWidthBound → RiemannHypothesis` elaborates (it would add an arithmetic route, not close one).
