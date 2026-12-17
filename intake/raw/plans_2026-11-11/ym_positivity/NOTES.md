# The Yang–Mills submission's positivity cluster, and the Weil kernel as a positive kernel

Tom 2026-11-11: "either I help solve their YM or we steal stuff from them", "Yes, take it".

## The cluster, compiled at the pin

Eight files of OpenAI's Yang–Mills submission (yang-mills-group/YM @ 55ba9fc36293, Apache-2.0; the copy in
`intake/raw/yangmills_ym/submissions/openai-20261028/submission/`), each read end to end, no forbidden constructs, their
imports Mathlib's and each other's. `build_ym_cluster.sh` compiles them unmodified at the pin, in import order, into
`.lake/intake_ym/` (gitignored); `build_ym_cluster.out`: no errors (three `letI` style suggestions in `Kolmogorov`).

| file | lines | what it gives |
|---|---|---|
| `YM/Analysis/Nonnegative.lean` | 101 | `YM.Analysis.NNKernel K`: every Gram matrix PSD; closed under `+`, scaling, `×` (Hadamard), powers, pull-back, pointwise limits (`closed`), `exp` |
| `YM/EveryPhase/Vitali.lean` | 90 | Vitali's theorem (used in `plans_2026-11-11/vitali_leeyang/`) |
| `YM/Distribution/Tests.lean` | 116 | Schwartz tests, Fourier conventions with `2π` constants proved |
| `YM/Hilbert/Kolmogorov.lean` | 129 | `YM.Kernel.host`: a positive kernel `K` on `X` gives a Hilbert space and `plant : X → H` with `⟨plant x, plant y⟩ = K x y`, dense span; bounded operators from bounds on finite sums |
| `YM/Compact/State.lean` | 107 | a `⋆`-representation of `C(X, ℂ)` (`X` compact) gives, for every vector, the Riesz–Markov spectral measure with `∫ f = ⟨v, A f v⟩` |
| `YM/Paley/Line.lean` | 117 | bounded holomorphic functions on the upper half-plane (`Air`): contour shift against Gaussian probes |
| `YM/Paley/Icon.lean` | 78 | uniqueness: two such functions agreeing on `ℝ` agree on the closed half-plane |
| `YM/Paley/Half.lean` | 114 | `supports`: if `F(p) = ∫ e^{i x(y) p} dμ(y)` on `ℝ` and `F` is bounded holomorphic on the upper half-plane, then `μ` lives on `{x ≥ 0}` |

## The wiring

`WeilKernel.lean`, compiled by `test.sh` against the cluster (`WeilKernel.out`: no errors, no warnings, 16 axiom lines
`[propext, Classical.choice, Quot.sound]`). Namespace `RH.YMPositivity`; the Weil kernel at level `x` is
`weilKernel x g h = weilBilin x g h` on the windows `Win x`.

- `weilBilin_comm` (symmetric on even functions, from the sealed `crossAutocorr_comm_of_even`) and
  `weilForm_combo_eq_sum` (the Weil form on a combination of windows is the Gram sum, from the sealed
  `weilForm_combo_all`).
- `stability_of_nnKernel`, `nnKernel_of_stability`, and **`rh_iff_weilKernel`**: Mathlib's `RiemannHypothesis` holds
  iff at every level `x > 1` the Weil kernel is an `NNKernel` (through the sealed `stability_iff_rh`,
  `mathlibRH_imp_thesisRH`, `leaf_of_thesisRH`, `riemann_hypothesis_of_zeta_ne_zero`).
- **`riemannHypothesis_of_weilKernel_limit`**: RH follows if at every level the Weil kernel is the pointwise limit of
  positive kernels (`NNKernel.closed`). This is the submission's pattern (positivity at every finite stage, kept in
  the limit) as a door; its open input is the family of positive kernels, `LIVE_PROOF.md` §0.4 item 13's
  "Wilson action" for the Weil form.
- `weilGram_of_rh`, `weilGram_norm`: under RH, Kolmogorov's Hilbert space of windows at each level, with
  `‖v_g‖² = weilForm x g`.
- **The proved levels** (added 2026-11-11, Tom: "can you look at current state we have level 3"). `nnKernel_of_level`
  (positivity of the Weil form on the windows of one level makes the kernel at that level an `NNKernel`); from the
  sealed `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`: **`weilKernel_nnKernel_le_seven_halves`** (the
  Weil kernel is a positive kernel at every level `1 < x ≤ 7/2`, unconditionally), `weilGram_le_seven_halves`
  (Kolmogorov's Hilbert space of windows at those levels, unconditionally), and **`rh_iff_weilKernel_gt_seven_halves`**
  (RH iff the Weil kernel is a positive kernel at every level above `7/2`).

## The bridge

Tom 2026-11-11: "we have both sides now", "so use them to prove it's obvious the connections bridge", "wire it".

- `gram_nnKernel`: the Gram kernel `⟨v x, v y⟩` of any family of vectors in a complex inner product space is an
  `NNKernel` (Mathlib's `Matrix.posSemidef_gram`): every Hilbert-space realisation is positive automatically.
- **`rh_of_realisations`**: if at every level `x > 7/2` the Gram kernels of a sequence of realisations `V x n` of the
  windows converge pointwise to the Weil kernel, RH holds (`NNKernel.closed`, then `rh_iff_weilKernel_gt_seven_halves`).
- **`rh_of_brandt_realisations`**: the same with Brandt levels `B n` and their Eichler inner product
  `(B n).ip` (through the sealed `RH.BrandtTower.ip_eq_inner`): the Brandt side's positivity on the bridge.
- **`rh_iff_gram_gt_seven_halves`**: RH iff at every level above `7/2` there is a Hilbert space of windows realising
  the Weil kernel. So the bridge's one input, the convergence, is exactly as strong as RH; the positivity half is free.

What has been tested of this bridge: `LIVE_PROOF.md` §0.4 items 12–13 (receipt `compute/receipts/2026-10-27_link5/`):
the Brandt pencil Gram is positive by construction and its limit is 0.60–0.96 from `Q_η`; no pencil Gram equals the
level's own Weil form (2–4 negative squares against at most one). A realisation through the Kazakov–Migdal model
(`plans_2026-11-11/ihara_km/`) is a different candidate: its Hilbert space and the map of windows into it are not built.

## Against the doors

- **Hilbert-space doors.** `RH.Window.zeta_ne_zero_of_definite_double` asks for one Hilbert space for all levels;
  Kolmogorov gives one per level (`weilGram_of_rh`). Joining them (an `ℓ²` sum over levels) is not done; it would add
  nothing the positivity does not already give.
- **Spectral doors.** `Paley.supports` and `Compact/State` are compiled; no door in `dag/ROUTES.md` takes a
  support-of-measure or a `C(X)`-representation hypothesis, so neither is wired.

## Not done

No open input is discharged: `rh_iff_weilKernel` is Weil's criterion restated, the proved levels are the sealed
level-three theorem in this language, and the limit door's family of positive kernels is not built. Not frozen; filed in `dag/backlog.tsv`. The E8 / four-dimensional reading of the Brandt side
(Tom: "we take that to 4d with e8") is not examined here.

## In the tree (2026-12-16)

`WeilKernel.lean` moved raw: `Vendor/Whole/Nov11/YmPositivity/WeilKernel.lean`, on the submission's two modules, now `Vendor.Whole.Nov11.YangmillsYm.Nonnegative` and `.Kolmogorov`. `build_ym_cluster.sh` reads those two from their old paths, so it no longer runs as written. Axioms: `Axioms.lean` → `axioms.out`. Record: `intake/raw/plans_move_2026-12-16/` (Tom: "yeah move evreything into the tree all the good stuff is sitting in intake").
