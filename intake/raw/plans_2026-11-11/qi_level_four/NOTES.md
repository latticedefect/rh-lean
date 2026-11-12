# `PFLevelK 4`: what a level-4 certificate has to prove

Tom 2026-11-11: "PFLevelK 4". The first step: the target, exactly.

## What the file proves

`LevelFour.lean`, compiled by `test.sh` against the module built by `../qi_chain/build.sh` (`LevelFour.out`: no errors,
no warnings, 7 axiom lines `[propext, Classical.choice, Quot.sound]`). Namespace `RH.QiLevelFour`.

| statement | what it says |
|---|---|
| `primeCombK_four` | on a level-4 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2)`: weight `log 3 (1 + χ₋₄(3)) = 0` at the inert prime 3, and `A_g(log 4) = 0` at the window edge |
| `primeCombK_three` | the same on a level-3 window |
| `QK` | `2M₀² + (1/π)(∫₀^∞ ĝ² k + ∫₀^∞ ĝ² k_χ) − 2(log 2/√2) A_g(log 2)` |
| **`weilFormK_four`**, `weilFormK_three_eq` | `weilFormK 4 g = QK g` on level-4 windows, `weilFormK 3 g = QK g` on level-3 windows |
| **`pfLevelK_four_iff`** | `PFLevelK 4 ↔ QK ≥ 0` on pole-free windows supported in `[−log 2, log 2]` |

So level 4 adds no prime to the `ℚ(i)` form: it is level 3's form (proved nonnegative, `RH.QiChain.pfLevelK_three`) on
windows of half-width `log 2` instead of `log 3/2`. The measured minimum (`compute/receipts/2026-11-08_dedekind_gaussian_ladder`,
pole-free, converged) is `λK(4) = 1.44`, against `λK(3) = 1.51`.

## Why level 3's proof does not extend

`RH.QiChain.weilFormK_three_ge` bounds `weilFormK 3` below by `2 weilForm 3 g` and uses the sealed `PFLevel 3`. At level 4
the same algebra needs `PFLevel 4` for `ζ`, which is open (`ζ`'s level-4 minimum is about `1e−7`). A level-4 certificate
for `QK` itself is needed.

## The certificate: two known shapes (`../../plans_2026-11-08/level_three/NOTES.md`)

- **Full-line Galerkin** (`level_three/{Cutoff, Complement, Arch, MatrixForm, Cross}.lean`, 84 results for `ζ`): a polynomial
  block, the complement floor `μ(n, T)`, and the coupling between them. For `ζ` it stopped at the coupling: a piece's edge
  jump gives a coupling of order `0.33 |p(a)|` against about `0.03` that `ζ`'s margin (`10⁻³`) affords. `QK`'s margin is
  `1.44`, so the crude coupling bound may be affordable.
- **Band reduction** (`level_three/band_port/`, the thesis's `FiniteCertificate.stability_band_of_finite`, about 3,400 lines,
  stated for `ζ`'s `weilForm` only): proved level 3 for `ζ`; porting it to `QK` means restating it with kernel `k + k_χ` and the
  `ℚ(i)` comb.

Neither is started for `QK`. Either first needs a sizing run registered under `compute/receipts/` (block size, complement
floor, coupling).

## Shots (Tom: "try a few more shots … with lean")

1. **`arch ≥ 0` from the sealed `RH.Thesis.Base.arch_nonneg_of_small`.** `QK ≥ 2 arch(g) + (2 − √2) log 2 ‖g‖²` on pole-free
   windows, so `arch ≥ −0.203 ‖g‖²` would do. The lemma's side condition at `x = 4` fails by a factor about `10⁴` (it is for
   tiny windows). Not usable.
2. **Level 3's algebra.** Needs `ζ`'s `PFLevel 4` (open). Not usable.
3. **A dual certificate, photon form** (in Lean): `MagicK`, **`pfLevelK_four_of_magic`**: far cosines `s_j > log 4` and
   `c Π_{log 4}` with `K + Σ d_j cos(τ s_j) + c Π ≥ 0` on `τ > 0` give `PFLevelK 4` (`QK_eq_spectral`: `QK g = (1/π)∫ĝ² K`;
   the sealed `spectral_cossum_far`, `photon_reads_pole`). The search `compute/receipts/2026-11-11_qi_four_magic`
   (inconclusive): LP certificates reach margin 0.21 on `τ ≤ 60` with 80 frequencies, but every coefficient sits at its bound
   (`Σ|d| = 200`) and the tail `τ ≥ 60` is not covered, since `K` grows only like `log τ`.
4. **A weighted dual certificate** (in Lean): `MagicKW`, **`pfLevelK_four_of_magicW`**: with the pole-free preimage
   (sealed `exists_Qpre`, `cosTransform_Q`: `ĝ = (τ² + ¼) ĥ`), `(τ² + ¼)²(K + c Π) + Σ d_j cos(τ s_j) ≥ 0` on `τ > 0` gives
   `PFLevelK 4`. The weighted shape grows like `τ⁴ log τ`, so a bounded cosine sum cannot break it at large `τ`; `c = 0` is
   the sealed `WeilMagic` shape. The search `compute/receipts/2026-11-11_qi_four_magicW` (**positive**, 72 LPs over 14
   workers, 30 s): normalised margins `min F/(τ² + ¼)²` up to 1.415 (against the measured minimum `λK(4) = 1.44`), and a sparse
   certificate with 7 frequencies, `Σ|d| = 322`, `c = −2.775`, fine-grid normalised minimum 0.708 on `[0, 40]` (step
   0.0005), tail bound 3.08 on `τ ≥ 40`. Its data: `certificate.json`. These are floating-point checks, not a proof: the
   Lean `lift` field for this certificate (rationalised; `s₁ − log 4 = 0.025`) is the remaining step.

## The Lean proof of the certificate (started; Tom: "Start the Lean proof")

`gen_cert.py` rounds `certificate.json` to 6-decimal rationals (`certificate_rational.json`) and prechecks it numerically
(parallel, 14 workers): normalised minimum `0.7077` on `[0, 20]`, absolute minimum `F(0) = 0.0442` at `τ = 0`.
`Lift.lean` (compiled by `test_lift.sh` against the module `build.sh` makes of `LevelFour.lean`; `Lift.out`: no errors,
no warnings, 8 axiom lines `[propext, Classical.choice, Quot.sound]`), namespace `RH.QiLift`:

| statement | what it says |
|---|---|
| `photonK_closed` | `Π_L(τ) = 2((1/2) sinh(L/2) cos(τL) + τ cosh(L/2) sin(τL))/(τ² + ¼)` (fundamental theorem of calculus) |
| `photonK_four` | `Π_{log 4}(τ) = ((3/4) cos(τ log 4) + (5/2) τ sin(τ log 4))/(τ² + ¼)` |
| `KQ_eq` | `K(τ) = 2k(τ) + π/cosh(πτ) + log 4 − √2 log 2 cos(τ log 2)` |
| `certC`, `certS`, `certD`, `certS_far`, `certD_sum_abs`, `certC_abs` | the rational certificate: frequencies `> log 4`, `Σ|d| ≤ 322`, `|c| ≤ 2.776` |
| **`lift_tail`**, **`cert_lift_tail`** | the certificate's inequality at every `τ ≥ 20` (`K ≥ 0.7` from `archKernel_ge_log_sharp`, `|cΠ| ≤ 0.361`, `(τ² + ¼)² ≥ 160000`) |

**Remaining: `0 < τ < 20`.** A checked rational computation (`decide +kernel`, no `native_decide`) over a partition of
`[0, 20]`, with a soundness lemma: on each piece a lower bound of
`F = (τ² + ¼)²(2k + π sech(πτ) + log 4 − √2 log 2 cos(τ log 2) + cΠ) + Σ d_j cos(τ s_j)` from
`k(τ) ≥ k(a) ≥ k(0) + Σ_{n<N} termK n a` (sealed `archKernel_mono`, `archKernel_ge_partial`, `archKernel_zero_gt_sharp`,
rational `termKq`), rational bounds for `cos`, `sin` (Mathlib's `Real.cos_bound`, `Real.sin_bound` with argument reduction
by `π` bounds) and for `sech`. Near `τ = 0` the cosine terms (`|d_j|` up to 148) cancel to `F(0) = 0.044`, so the pieces
there need Taylor polynomials in `τ` with exact moment sums `Σ d_j s_j^{2m}` rather than per-term interval bounds; on
`[1, 20]` the margin grows with `(τ² + ¼)²` and coarse pieces suffice.

So `PFLevelK 4` is now a pointwise inequality in one real variable for a certificate still to be found. Checking a
certificate in Lean uses the sealed `archKernel_mono`, the `ArchEnclosure` tables (`k(τ) − k(45)` on `[0, 45]` to
`2.5·10⁻¹³`), `archKernel_ge_log_sharp` (`τ ≥ 3`) and `archKernel_zero_gt_sharp`, and the kernel identity
`k_χ = k + π sech(πτ) + log 4`.

Not frozen; filed in `dag/backlog.tsv`.

## `PFLevelK 4` proved (Tom: "continue", "Restart smaller")

**`RH.QiCheck.pfLevelK_four : PFLevelK 4`**, unconditional, axioms `[propext, Classical.choice, Quot.sound]`
(`Cover.out`), and **`riemannHypothesis_of_pfLevelK_ge_five`**: `WeilCriterionK` and `PFLevelK n` for every `n ≥ 5` give
Mathlib's RH. The chain, file by file (all compiled at the pin; modules in `.lake/intake_build/`, gitignored):

| file | role |
|---|---|
| `CheckComp.lean` (`build_check.sh`) | the rational checker: outward-rounded dyadic intervals; cos/sin by halving to `2⁻¹⁷`, `Real.cos_bound`/`sin_bound`, doubling; `kLow` (`k(0) > −5.381` plus 60 series terms); `expUp`; the six parts of a piece's lower bound `pieceLB`; `checkPiece` |
| `CheckSound.lean` (`test_sound.sh`) | soundness: `imul_mem`, `cosSin_mem`, `kLow_le`, `exp_le_expUp`, `term_bound`/`list_bound` (the cancelling cosine sum, second-order centred form), the part lemmas, **`piece_sound`** (a piece passing `checkPiece` has `F > 0` on it) |
| `chunks/` (124 files, `build_chunks.sh`, `build_one_chunk.sh`; log `build_chunks.log`) | the 496 pieces of `[0, 20]` (step `1/128` on `[0, 1]`, `1/64` on `[1, 4]`, `1/16` on `[4, 10]`, `1/8` on `[10, 20]`), four per chunk, each by `decide +kernel`: 124 ok, 0 failed, at most 29 s per chunk, 5 processes |
| `CoverCore.lean` | `cover`, `region_pos`, `Fexp_eq` (the certificate function in `MagicKW`'s form), **`pfLevelK_four_of_regions`** (the certificate `MagicKW` built from the four regions and `cert_lift_tail`) |
| `Cover.lean` | `region0` … `region3` from the chunks, **`pfLevelK_four`**, **`riemannHypothesis_of_pfLevelK_ge_five`** |

The pieces were chosen by `checker_proto.py` (exact `Fraction` arithmetic; tightest lower bound 0.0019 near `τ = 0.12`); the
kernel decides every one. A first run with 14 processes and 16-piece chunks thrashed (memory full) and was stopped on
Tom's word; four-piece chunks with 5 processes took about 10 minutes.

**What is left on the route:** `WeilCriterionK` (classical, the explicit formula of `L(·, χ₋₄)`), and `PFLevelK n` for
every `n ≥ 5`. At level 5 the split prime 5 sits at the window edge (`A_g(log 5) = 0`); the new term is the prime power 4,
weight `log 2/2`, so the level-5 kernel is `KQ − log 2 cos(τ log 4)`. The K3 step fails from step 5 (`dedekind_transfer`:
the prime 5 entering at levels above 5). A level-5 certificate of this file's shape (frequencies `> log 5`, photon
`Π_{log 5}`) was found numerically on 2026-11-12: `compute/receipts/2026-11-12_qi_five_magicW` (positive; sparse: 14
frequencies, `Σ|d| = 677`, `c = −0.152`, normalised minimum 0.422 on `[0, 40]`, tail bound 2.55). Its Lean check (this
folder's checker with `log 5`, `√5` and the new cosine) is not started.
