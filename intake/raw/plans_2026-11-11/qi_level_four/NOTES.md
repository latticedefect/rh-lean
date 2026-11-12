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

So `PFLevelK 4` is now a pointwise inequality in one real variable for a certificate still to be found. Checking a
certificate in Lean uses the sealed `archKernel_mono`, the `ArchEnclosure` tables (`k(τ) − k(45)` on `[0, 45]` to
`2.5·10⁻¹³`), `archKernel_ge_log_sharp` (`τ ≥ 3`) and `archKernel_zero_gt_sharp`, and the kernel identity
`k_χ = k + π sech(πτ) + log 4`.

Not frozen; filed in `dag/backlog.tsv`.
