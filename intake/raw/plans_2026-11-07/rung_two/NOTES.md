# rung_two — `widen_core` at n = 2 (intake, 2026-11-07)

Tom: "see if you can make progress", "Yes, build it", "can we just use the lean proof please", "lets stop here and just
move stuff into the intake clean it up and stage", "also any work in this session scratch its long".

Intake material: not built, not in the DAG, not in the lock. Nothing here is a registered test or a verdict on a hint;
the numbers in §3 are working numbers from this session's scratch scripts, kept with the scripts that made them and
not receipted.

## 1. What is kernel-checked (`RungTwo.lean`, lean-lsp at the pin, `[propext, Classical.choice, Quot.sound]`, no `sorry`)

| Declaration | Statement |
|---|---|
| `weilForm_two_eq` | on a pole-free window of level 3, `weilForm 2 g = (1/π) ∫_{τ>0} ĝ² K₂`, `K₂ = k − √2 log 2 · cos(τ log 2)` |
| `K2_ge_m1` | `K₂(τ) ≥ m₁ = log(45/2π) − 17/45 − √2 log 2` for `τ ≥ 45` (sealed `ArchLogSharp.abs_archKernel_sub_log_le`) |
| `weilForm_two_ge` | `m₁ ∫ g² + (1/π) ∫_(0,45] ĝ² (K₂ − m₁) ≤ weilForm 2 g` (the flattening) |
| `LowBand`, `rung_two_of_lowBand` | `LowBand` (the left side above is ≥ 0) gives `0 ≤ weilForm 2 g`, i.e. `widen_core` at n = 2 |
| `expTail`, `expTail_mono`, `abs_cos_sub_taylor_le`, `abs_integral_cos_le_of_moments` | a function on `[-a, a]` with vanishing moments below `n` has `|∫ r cos(τw)| ≤ (∫ |r|) · (e^{|τ|a} − Σ_{m<n} (|τ|a)^m/m!)` |
| `integrable_of_bdd_supp`, `continuous_cosTransform`, `abs_cosTransform_le`, `sq_integral_abs_le`, `quad_nonneg`, `continuous_K2`, `integral_cosh_eq_zero` | helpers (Cauchy–Schwarz on `[-a, a]`; a pole-free window is orthogonal to `cosh(w/2)`) |
| `bandForm`, `BandBasis`, `lowBand_of_cert` | `LowBand` from a finite even orthogonal basis on `[-a, a]` (`a = log 3 / 2`) spanning the even polynomials below degree `n`, with `cosh(w/2)` approximated to `ε`, `|K₂ − m₁| ≤ M` on `(0, 45]`, `expTail n (45a) ≤ E`, the matrix inequality `μ ΣGα² ≤ m₁ΣGα² + ΣΣ αᵢαⱼ bandForm(pᵢ, pⱼ) + ρ(Σ αᵢ ∫ pᵢ cosh(w/2))²` and the tail inequality |

## 2. What is open
- An instance of `BandBasis`: even Legendre `P₂ᵢ(w/a)`, `i < 38`, `n = 76` (Taylor remainder). Mathlib has
  `Polynomial.shiftedLegendre` with Rodrigues' formula (`Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean`); orthogonality,
  norms and the transform bound `|∫ P_k(u) cos(xu) du| ≤ 2x^k/(2k+1)!!` (k integrations by parts) are not in Mathlib.
- The numbers: `M`, `E`, `m₁` and the matrix inequality, whose entries are the band integrals `bandForm(pᵢ, pⱼ)`. With the
  transform bound only the entries of degree below about 40 need to be computed; they need about `10⁻⁷`, since the
  margin of the flattened form is about `6.2 · 10⁻⁴` (§3). No validated-quadrature tool for them exists in the repository.

## 3. Scratch computations (scripts in `scripts/`, outputs in `outputs/` where saved; not receipted)

| Script | Question | Output (as printed) |
|---|---|---|
| `check.py` | `k(τ) = k(0) + 2∫₀^∞ (1 − cos τt) H(t) dt`, `H(t) = Σ_j e^{−(2j+½)t} = e^{t/2}/(2 sinh t)`; coefficients of the 2·log 3-periodic extension | identity to 1e−31 at τ = 0.5 and 1.5e−17 at τ = 2 (quadrature error grows to 5.6e−4 at τ = 40); periodic coefficients negative at m = 0, 1, 3 (−3.988, −0.494, −0.627) |
| `galerkin.py` | smallest pole-free eigenvalue of `weilForm 2` on level-3 windows (frequency side, bump Legendre basis) | 5.43e−3 (N = 4) … 1.015e−3 (N = 20); one negative square on all windows |
| `nullvec.py` | zeros of the near-null window's transform | 14.1479, 21.1641, 25.4539, 31.5723, … (ζ: 14.1347, 21.0220, 25.0109, 30.4249) |
| `deflate.py` | smallest eigenvalue against the prime-2 weight | 0.0852 (×0), 9.92e−4 (×1), −5.03e−4 (×1.01); zero at ×1.006646 |
| `lp.py` | far throat modes `e^{−(2j+½)(t−log 3)}` + photon certificate, margin ε | −0.753 (J = 1) … −0.252 (J = 16) |
| `lp2.py` | wider family | superseded: its `(u−L)e^{−a(u−L)}` column had a sign error (mass inside the window); its positive values are not valid |
| `lp3.py` | `lp2` corrected, with a tail constraint | −0.272 (throat rates); others fail the fine-grid check |
| `lp4.py` | rates 0.5–60, point masses, finer grid | −0.241, −0.049, −0.045, −0.031 (fine-grid check agrees) |
| `lp5.py`, `lp6.py` | add `(u−L)^k e^{−a(u−L)}`, k ≤ 3 | −0.140, −0.027, −0.011 (best checked); `lp6` (T = 1500) solver status 4 (`outputs/lp6.out`) |
| `dipcheck.py`, `lp7.py`–`lp9.py` | the dipole kernel `t sinh(t/2)` on `|t| < log 3` (vanishes on pole-free windows: −3.5e−19, control 3.3e−5); certificates with it | interior point solver status 4 (`outputs/lp8_ipm.out`); dual simplex: photon −0.0155 (checked −0.0165), photon + dipole −0.0102 (checked −0.0158) |
| `lpw.py` | certificate in the base case's weighted form `(τ² + ¼)²` | ill-conditioned: −0.055, −0.046, −0.028 with checked values −0.094, −0.226, −0.306 |
| `flat.py`, `flat2.py` | minimum of the flattened form against the cutoff τ₁ and m₁ | τ₁ = 20: −1.26e−3; 30: +3.41e−4; 45 (sealed m₁ 0.6107): +6.19e−4; 45 (m₁ = k(45) − √2 log 2): +7.04e−4; 50: +6.88e−4; 100: +8.73e−4 |
| `smooth.py`, `viol.py` | smooth Butterworth / throat-mode cutoff | `A ≤ k` holds with exact k; margins −2.9e−3 … +5.4e−4, positive only when the kernel is flat from τ ≈ 100 |
| `zeromode_lower.py` | flattened minimum at mp.dps = 30, Legendre N = 16, 24, 32 (`outputs/zeromode_lower.out`) | 6.19374724891e−4 (sealed m₁), 7.03982658692e−4 (m₁ = k(45) − √2 log 2); N = 24 and 32 agree |
| `zeromode_upper.py` | Rayleigh–Ritz on the exact window-space form (`H`, `k(0)` closed form) | 9.5195e−4, 9.4791e−4, 9.4633e−4 (N = 16, 24, 32) |
| `tailcheck.py` | band energy below τ = 45 of normalised Legendre beyond degree 62 | ≤ 6.6e−42 |
| `arbtest.sage` | Arb API check (digamma, ₀F₁, integration) (`outputs/arbtest.out`) | API works; not used further |

Previously seen elsewhere: λ(3) = 9.451e−4 (`compute/receipts` `widen_budget`, 2026-11-01).
