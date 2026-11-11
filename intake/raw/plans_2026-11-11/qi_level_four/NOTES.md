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

Not frozen; filed in `dag/backlog.tsv`.
