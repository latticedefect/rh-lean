# The Lee–Yang opening (intake, 2026-11-17; an Opus agent's pass)

The question (Tom: "launch another one for the lee yang opening"): a sequence of Lee–Yang objects built without the zeros of
`ζ` that converges to `Ξ`. `dag/STATE.md` §9 said the tapered sampled kernel had never been tried. I tried it, and some
variants, by quick tests and in Lean.

**Results in one paragraph.**
1. **Tapering makes it worse.** At every window `L ≥ 1`, every smooth taper I tried puts more roots off the circle than the
   hard window does.
2. **Why: a zero-count deficit at the crossover.** The off-circle roots of the hard window come from a counting mismatch at
   the crossover height `t*`, where `Ξ` and the window's edge term have the same size. A one-line formula,
   `2(L t*/π − N_Ξ(t*))`, predicts the receipt's large-`N` off-circle counts (12, 20, 36, 61, 100 against the measured
   12, 20, 36, 60, 98). So the failure is forced by the counting, not a Gibbs effect that a taper could cure.
3. **Removal is what works best.** Replacing each off-circle root pair by a double root at `z = −1` gives polynomials whose
   roots are all on the circle by construction. Their approximants are within 2.4%–16% of `Ξ/Ξ(0)` at windows 1.5–2.0
   (the hard window's circle-rooted members were at 75%).
4. **New Lean.** A door for such products, `rh_of_unitRoot_products`. An obstruction for the Eneström–Kakeya / Cohn
   mechanism, `uShape_window_bound`. Cohn's theorem, `cohn_root_on_circle`. The Rademacher circle theorem.

## Files
- `LeeYangOpening.lean`: namespace `RH.LeeYangOpening`, 1 definition, 13 theorems.
  - Compiled with `lake env lean intake/raw/plans_2026-11-17/leeyang_opening/LeeYangOpening.lean`: exit 0, no warnings.
  - The output is in `LeeYangOpening.out`: 13 axiom lines, each `[propext, Classical.choice, Quot.sound]`.
  - Imports: the sealed `Theorems.Thm_RH_ConnectLeeYang_rh_of_leeYang_approximants`, plus Mathlib's
    `Algebra.Order.Chebyshev` and `Analysis.SpecialFunctions.Complex.Circle`.
- `scratch/`: the quick-test scripts and their outputs. **Every number below from `scratch/` is a quick test, not a receipt.**
  - Scripts are run as `sage -python <script>` (Python 3.14, mpmath 1.4.1), with up to 8 processes.
  - They import `compute/sage/sampled_polya/sampled_polya.py` (read end to end) for `Phi`, `T_eval`, `sign_count`,
    `cheb_to_mono` and `xi_grid`/`E_err` (relative sup error on the tied-scale grid `|t| ≤ 10`, 24 angles).

## What I read / did not read
**Read:**
- `CLAUDE.md`.
- `dag/STATE.md`:
  - lines 1–79 (§0–§3 and the §4 table head);
  - §7 (lines 134–184);
  - §9–§10 (lines 195–230);
  - the §4 rows "Lee–Yang / Ruelle", "Brandt sites and couplings" and "P2, the theta chain", via grep.
- `intake/raw/plans_2026-11-12/p2_theta/NOTES.md` (whole).
- `compute/receipts/2026-11-12_sampled_polya/RESULTS.md` (whole), `proposal.md` (whole), `RUN.md` (head).
- `compute/sage/sampled_polya/sampled_polya.py` (lines 1–190 and the controls stage).
- The sealed statement `Theorems/Thm_RH_ConnectLeeYang_rh_of_leeYang_approximants.lean`.
- The header of `P2Door.lean`.
- The list of `Theorems/Thm_RH_ConnectLeeYang_*`, `…ConnectRuelle_*`, `…Ruelle_*` and `…DeBruijn*` files (names only).

**Not read:**
- `dag/ROUTES.md`.
- `LIVE_PROOF.md` §8: not searched, so earlier negatives on Pólya, de Bruijn, Laguerre, Jensen or Newman are not checked
  against what follows.
- `dag/STATE.md` lines 80–133 (except the grep rows), 185–194 and 231–298.
- The proofs of `stages_not_tendsto_xi` (`Vendor/Nov01/NoGoXi.lean`) and `CoupledNoGo`.
- The `ruelle/`, `vitali_leeyang/`, `brandt_sites/`, `debruijn/`, `door_debruijn/`, `polya/`, `jensen/`, `leeyang_hurwitz/`
  and `connect_leeyang/` folders.
- The tied-scale receipts.
- `dag/intake_graph.jsonl`, `dag/graph.jsonl`, `compute/INDEX.md`, `dag/backlog.tsv`.
- The sealed `RH.Hammer.DeBruijnWired.*` files beyond their names: their `realRooted_of_eighth`, `deBruijnStrip_of_ge_eighth`
  and `lambdaT_le_eighth` suggest de Bruijn's `Λ ≤ 1/8`-type theorem is already in the record. That is relevant to
  candidate C5 and I did not check it.

## Candidates

### C1. The tapered sampled kernel (direction 1)
**(i) The object.** `Q(z) = Σ_k w(|u_k|/L) Φ(u_k) z^k`, with `u_k = σ(k − N/2)` and `σ = 2L/N`. It is built from Pólya's
`Φ` alone. Tapers `w(x)` on `x ∈ [0, 1]`:
- `hard`: 1.
- `tukeyf`: equal to 1 up to `1 − f`, then `cos²` down to 0.
- `bump`: `exp(1 − 1/(1 − x²))`.
- `pow4`: `(1 − x²)⁴`.

**(ii) Quick test.**
- Command: `LS=1.0,1.5,2.0 NS=128,256 sage -python scratch/tapered.py scratch/taper1.jsonl`.
- Method: roots on the circle counted as twice the sign changes of `T` on `(0, π)` at `40N` points, checked at `160N`
  points (equal everywhere).
- Precision: `dps = 1.5πe^{2L}/ln 10 + 80`. Counts were unchanged at `dps = 300` for three cases (`scratch/dpscheck.out`).

Results at `N = 256`, given as roots on the circle out of 256, with `E` in brackets:

| L | hard | tukey0.25 | tukey0.5 | tukey1 | bump | pow4 |
|---|---|---|---|---|---|---|
| 1.0 | 244 (3.6e-5) | 184 (2.9e-3) | 124 (0.046) | 240 (0.31) | 238 (0.19) | 242 (0.43) |
| 1.5 | 220 (2e-32) | 176 (3.3e-9) | 120 (4.0e-4) | 208 (0.15) | 216 (0.075) | 198 (0.23) |
| 2.0 | 158 (2e-32) | 156 (2e-32) | 116 (1.4e-7) | 94 (0.090) | 158 (0.040) | 86 (0.14) |

**No taper reduces the off-circle count below the hard window's at any `L ≥ 1`, and most increase it.** Where a taper keeps
`E` small, it has more roots off the circle. Where it nears the hard window's count, `E` is far from `Ξ`.

**(iii) The mechanism (direction 2).**
1. Take the crossover height `t*`: there the envelope of `|Ξ|` equals the window's edge term `4Φ(L)/t`. Then compare
   `2(L t*/π − N_Ξ(t*))` with the receipt's large-`N` off-circle counts. Here `N_Ξ` is `mpmath.nzeros`.
   - Script: `scratch/deficit.py`; output `scratch/deficit.out`.

   | L | predicted | measured |
   |---|---|---|
   | 0.75 | 7.8 | 4 |
   | 1.0 | 11.7 | 12 |
   | 1.25 | 20.0 | 20 |
   | 1.5 | 35.6 | 36 |
   | 1.75 | 61.0 | 60 |
   | 2.0 | 99.7 | 98 |

2. Why the count balances this way. A window of type `L` has zeros of density `L/π` in its tail. Below `t*` the approximant
   carries only `Ξ`'s zeros, whose density is `log(t/2π)/2π`, and that is less than `L/π` while `t < 2πe^{2L}`. The
   missing zeros leave the line at the crossover. The deficit grows with `t*` until `t = 2πe^{2L}` and returns to zero only
   at `t_b = 2πe^{2L+1}`.
3. So reducing the edge amplitude moderately, which is what a taper does, raises `t*` and makes things worse. This matches
   the table.
4. Balance would need an edge amplitude near `Ξ(t_b) ≈ e^{−(π²e/2)e^{2L}} = Φ(L)^{4.27}`. That is the size of `Φ(L + 0.73)`,
   so the window would have to be wider than itself.
5. **Verdict for direction 2: the edge failure is forced by the zero count, not a Gibbs effect.** The derivation is
   heuristic (not proved), but it agrees with the receipt to one or two roots at every `L ≥ 1`.

**(iv)** RH-equivalent: no; the family simply fails.
**(v)** The open part is computable, and the run above computed it.
**(vi) Dismissed:** quick-test negative, with the mechanism above.

### C2. Eneström–Kakeya / Cohn coefficient conditions (Lakatos–Losonczi, Chen, Pólya's finite cosine transforms)
**(i) The object.** A palindromic `Q = z^M R + R*`, with `R = a_M/2 + a_{M+1}z + … + a_N z^M`.

**(ii) Proved in Lean.**
- `cohn_root_on_circle`: if `R`'s roots are in the closed disc and `|c| = 1`, every root of `z^m R + c R*` (`m ≥ 1`) is on
  the circle. It is proved with the Blaschke inequality `blaschke_identity`.
- Eneström–Kakeya puts `R`'s roots in the disc when `a_M/2 ≤ a_{M+1} ≤ … ≤ a_N`, i.e. when the coefficients rise toward
  the window edge (a U-shape). Pólya's `∫_0^1 f cos(zt) dt` with `f` increasing is the continuous version. This step is
  classical and not formalised here.
- `uShape_window_bound`: U-shaped weights, stated as `MonovaryOn w (k − N/2)²`, give a normalised second moment of at least
  `L²/3`, so `L² ≤ 3V`. The proof uses Mathlib's Chebyshev sum inequality and `sum_sq_shift`.
- Locally uniform convergence to `Ξ` fixes the second moment at `−Ξ''(0)/Ξ(0)`, by Weierstrass on derivatives. That step is
  not formalised; it is the reading that turns the theorem into the obstruction.

**(iii)** Nothing is open for this mechanism. It is excluded in its own form (bounded windows). Excluding it completely
would also need "`Ξ` is not of bounded exponential type", which is not in Lean.

**(iv)** No.
**(v)** —
**(vi) Dismissed as a route.** A taper (decreasing to the edge) is the opposite of the shape this mechanism needs. `Φ` is
∩-shaped, so the only no-hypothesis circle mechanisms for ∩-shaped coefficients are the ferromagnetic ones (C4).

### C3. Removal of the off-circle roots (new; differs from the record in that the polynomial is repaired, not discarded)
**(i) The object.** `Q_rem = Q · ∏_{off pairs} (z + 1)² / ((z − z₀)(z − z₀⁻¹))`, with `Q` the hard-window sampled
polynomial. Its roots are those of `Q` on the circle, plus `−1` for each off-circle root of `Q`.
- It is computable from the `Φ` samples: the roots of an explicit polynomial. No zeros of `ζ` are used.
- It is a `unitRootProd`.
- By `removal_factor`, in the `σ → 0` limit it is `Ξ_L(t) / ∏(1 − t²/t₀²)` over the off-line zeros `t₀` of the truncated
  transform.

**(ii) Lean.**
- `rh_of_unitRoot_products`: the sealed `rh_of_leeYang_approximants` with `hLY` and `hSI` discharged for any product
  `∏(z − e^{iφ_j})`.
- `removal_factor` (the algebra).
- Circle roots for `Q_rem` are by construction.

**Quick tests.**
- Scripts: `scratch/remove.py`; outputs `remove.jsonl`, `remove2.jsonl`, `remove3.jsonl`.
- `R`'s roots by `mp.polyroots`. A root counts as on the circle if `|log|z|| < 10⁻²⁰`.
- `E_rem` is computed from the product form.
- `remove.jsonl` was made with the script's first, fixed task list. The script was then changed to take the tasks from
  `TASKS`: `TASKS=1.5:192,1.75:192,1.75:256,2.0:256` made `remove2.jsonl`, and `TASKS=1.5:256,1.75:384,2.0:384` made
  `remove3.jsonl`.

| L \ N | 64 | 128 | 192 | 256 | 384 |
|---|---|---|---|---|---|
| 1.0 | 0.21 | 0.28 | | | |
| 1.25 | 0.081 | 0.11 | | | |
| 1.5 | 0.60 | 0.047 | 0.044 | 0.075 | |
| 1.75 | | 0.31 | 0.097 | 0.024 | 0.027 |
| 2.0 | | 0.74 | | 0.16 | 0.048 |

- The lowest values were 0.024–0.048 at `L = 1.5–2.0`, against the hard window's best circle-rooted `E = 0.67` (`L = 0.25`,
  `N = 4`; the receipt). Cells with `N` too small for the large-`N` off-count (receipt table) are unresolved.
- The moved zeros are not near the real axis: `t₀` has real parts 24–224 and imaginary parts up to 23, 92, 166 and 291 at
  `L = 1, 1.5, 1.75, 2`.
- The variant that projects radially onto the circle instead (`scratch/project.py`) is worse: `E` 0.40–0.70 (`project.jsonl`).

**(iii) Open.** `G3` for `Q_rem`: `Q_rem → Ξ` locally uniformly along a schedule `L → ∞`, `σ → 0`. It splits in two.
- (a) The removed crossover zeros' effect, `Σ 1/|t₀|²` over the removed `t₀`, tends to 0. The heuristic estimate is
  `D/t*² ~ e^{−2L}`. It is not settled by the numbers above, which plateau at 2–8%, and `N` and `L` are entangled.
- (b) No off-line zero of `Ξ_L` stays at bounded height.

**(iv) RH-equivalent: believed, not proved in Lean.** By Hurwitz, (b) for every height is RH, given `Ξ_L → Ξ`.

**(v) Computable.**
- (a) is an explicit two-term asymptotic regime, `Ξ` against `Φ(L) sin(Lt)/t`, which Rouché in boxes around `t*` could
  settle.
- (b) at any fixed height `T` follows from the numerical verification of RH below `T` plus Hurwitz. That verification uses
  the zeros' location and is not in Lean.
- The hard part is uniformity: no off-line zeros of `Ξ_L` below a height `T(L) → ∞`.

**(vi) Keep.** This is the first Pólya-built family in the record that is circle-rooted and within a few percent of `Ξ` on
`|t| ≤ 10` at `L = 1.5–2`. The door is in Lean. Its hard part is (b), which I could not reduce further.

### C4. Curie–Weiss–Rademacher coefficients (directions 3 and 4: a ferromagnet from the kernel's structure)
**(i) The object.** `a_k = C(N,k) b(2k − N)` with `b(m) = ψ(im)`, where `ψ(s) = e^{−βs²} ∏ cos(h_j s)` is even and of
Laguerre–Pólya class. Then `Q(z) = E[(e^{−G} + z e^{G})^N]`, with `G` a Gaussian plus independent `±h_j` (a common field on
`N` spins).
- The Gaussian part is the Curie–Weiss ferromagnet (constant `J`), which the sealed `isingZ_diag` and `ruelle_core` cover.
- Each `±h` factor is `rademacher_root_on_circle`.
- The composition of several factors is believed true (Schur–Szegő composition of circle-rooted polynomials). It is not
  formalised.
- In the kernel variable, the binomial `C(N,k)` acts as a Gaussian taper `e^{−u²/(σL)}`, and `ψ` must supply
  `Φ(u) e^{u²/(σL)}`. This is the discrete form of Pólya's universal factors: the de Bruijn factor `e^{tu²}` is Curie–Weiss
  coupling.

**(ii) Quick tests.**
- Necessary conditions, all of which hold:
  - `(log Φ)''' < 0` on `(0, 2.4]` (`scratch/logphi3.out`).
  - The even Taylor coefficients of `log Φ` at 0 alternate as a sum of `log cosh` terms requires:
    `(log Φ)⁽⁴⁾(0) = −143.0`, `(log Φ)⁽⁶⁾(0) = +1548.7`, `(log Φ)⁽⁸⁾(0) = −244113` (`scratch/taylor.out`).
  - The Hankel check `m₂m₄ ≥ m₃²` holds: `71.5 · 897.5 ≥ 96.8²`.
- Sufficient condition, failing: an NNLS fit of `f'' = (log Φ)'' + 2γ` by `Σ c_j η_j² sech²(η_j u)` on `[0, L]`.
  - Outputs: `scratch/sechmix.out`, `sechmix2.out`.
  - Relative residuals were 0.18–0.35 at the smallest admissible `γ`.
  - The absolute residual levels off at about 3.7 (`L = 1`) and about 30 (`L = 1.5`) as `γ → ∞`.
  - NNLS always picked one `η`, so this may be a conditioning artefact.
- The exact representation of the hard-window samples is ruled out by the receipt itself: a member of this class would be
  circle-rooted. So only an approximate representation, extended beyond the window, could work.

**(iii) Open.** Whether `Φ(u)e^{γu²}` on `[−L, L]` is close enough to `const · ∏ cosh(η_j u)` (a positive `sech²`
scale-mixture condition).
- Its Mellin form divides by `∫ sech²(u) u^{s−1} du = 4Γ(s)2^{−s}(1 − 2^{2−s})ζ(s − 1)`. So `ζ` enters, shifted to
  `Re s ∈ (1, 2)`. I did not pursue this.

**(iv)** Unknown.
**(v)** The condition is computable: a positivity (moment) test. The mechanism is Lee–Yang / Schur–Szegő.
**(vi) Kept, weakly.** The necessary conditions pass and the first sufficient test fails. It needs a better fit than NNLS
before it is dismissed.

### C5. de Bruijn's `H_t`, `t ≥ 1/2` (Polymath: `t ≥ 0.2`), and Pólya's `Ξ*` (the `K_{iz}` Bessel transform)
- No-hypothesis real-zero theorems built from `Φ` without primes. Neither converges to `Ξ`: `H_t` does only as `t → 0`,
  which is `Λ ≤ 0`, RH restated (kind 4).
- The sub-statements for smaller explicit `t₀` need RH verified to finite height.
- The sealed `RH.Hammer.DeBruijnWired.*_eighth` names suggest de Bruijn's theorem is in the record; I did not read them.
- **Dismissed as a route:** the open part is the zeros' location restated.

### C6. Theta's lattice zeros (G4) carried to `Φ` (direction 3)
- G4 is about theta's elliptic variable `z`. `Ξ`'s zeros live in the Mellin variable of `τ`, and no composition here carries
  zero location through a Mellin transform.
- The minus sign in the `n²` term is avoided by `2Φ = −½(−∂² + ¼)K` with `K > 0` (G1). But a Lee–Yang property of `K`'s
  transform would be RH again, since its transform is `Ξ` divided by a polynomial.
- **Dismissed:** nothing to compute.

### Direction 4, plainly
A ferromagnet's coefficients are positive. If its approximants converge to `Ξ` locally uniformly, the normalised coefficient
measures converge to `Φ du/∫Φ` (exponential moments converge; reading, not proved here). So a Lee–Yang route lives on the
kernel (`Φ`, theta) side. The primes can enter only through a representation of `Φ` such as the sum over `n`. The Euler
side's no-go theorems are about measures on `log n` that are not near `Φ`. In what I read, no statement connects the two in
a form a Lee–Yang argument could use.

## The doors
- **`RH.LeeYangOpening.rh_of_unitRoot_products`**
  - Hypotheses: `n k`, angles `φ k j`, `c k ≠ 0`, `σ k > 0`, and `c_k ∏_j (e^{iσ_k t} − e^{iφ_{k,j}}) → xiLine` locally
    uniformly.
  - Applies the sealed `RH.ConnectLeeYang.rh_of_leeYang_approximants`.
  - Open input: the convergence only. For C3 it is G3 for `Q_rem`.

No other door. `cohn_root_on_circle`, `rademacher_root_on_circle` and `uShape_window_bound` are tests (circle mechanisms and
an obstruction). No door applies them, so `dag/backlog.tsv` would say `no route` for them.

## Proposed next experiments
1. **C3 at larger windows with the continuum limit separated from `N`.**
   - Compute `E_rem(L)` in the `σ → 0` limit directly: `Ξ_L / ∏(1 − t²/t₀²)`, with `t₀` the non-real zeros of
     `Ξ_L(t) = 2∫_0^L Φ cos(tu) du`, found by the argument principle in boxes around `t*`.
   - Windows `L = 1 … 3`.
   - Refuting result: `E_rem` not decreasing in `L` beyond 1.5.
   - Relates to `2026-11-12_sampled_polya` and the thesis's `325_truncated_transform_strip`.
2. **C3, part (b).** For each `L`, the lowest non-real zero of `Ξ_L`. Prediction: it is at about `t*(L) = 4e^{2L}` and never
   lower.
3. **C4.** A better-conditioned fit (log-domain least squares with positivity, or a Hankel test) of
   `log Φ + γu² = const + Σ c_j log cosh(η_j u)` on `[−L, L]`. If it fits to `10⁻⁶`, build the Curie–Weiss–Rademacher
   polynomial and count its roots directly.

## Proposed experiment 1, run as a quick test (2026-11-17, the main session; Tom: "Yes, test it")
**Question.** Does the removal family's error fall as the window widens, with the continuum limit `σ → 0` separated from `N`?
Refuting result, fixed above: `E_rem` not decreasing in `L` beyond 1.5.

**Objects.** `Ξ_L(t) = 4∫_0^L Φ(u) cos(tu) du`. Its non-real zeros `t₀` in the open first quadrant. The repaired function
`W_L(t) = (Ξ_L(t)/Ξ_L(0)) / ∏_{t₀} (1 − t²/t₀²)(1 − t²/t̄₀²)`, the `σ → 0` limit of `Q_rem` by `removal_factor`. `E_rem(L)`: the
receipt's error of `W_L` against `Ξ/Ξ(0)` on its grid (`|t| ≤ 10`, 24 angles, `sampled_polya.xi_grid`).

**Method** (`scratch/continuum.py`; every number is a quick test, not a receipt).
- `Ξ_L = Ξ − R_L` with `R_L(t) = 4∫_L^∞ Φ cos(tu) du`, the tail, by Gauss–Legendre panels in `v = e^{2u}`; `Ξ` by mpmath's
  `zeta` and `loggamma` (this is the same function `Ξ_L`, computed without cancellation; no zero of `ζ` is an input). `dps = 30`.
- The zeros are the solutions of `R_L/Ξ = 1`. From a seed near the axis they are followed along `log(R_L/Ξ) = 2πik`
  (path following, then Newton); a grid of Newton starts near the axis end catches zeros the chain steps over.
- Checks: `Ξ = (direct integral over [0, L]) + R_L` to `2·10⁻³⁰` at five points; the tail's derivative against a difference
  quotient to `10⁻¹⁹`; every zero's residual `|Ξ_L/Ξ| ≤ 4·10⁻²²`; between consecutive chain zeros `(1/2πi)∫G′ = 1` to `0.013`
  (no solution between them); the count of non-real zeros in `[0, X] × [0.25, Y]` by the argument principle: 3, 5, 9, 15, 25 at
  `L = 1 … 2`, equal to the zeros found (the chain alone had 24 at `L = 2`; the grid of starts added the one at `220.74 + 0.451i`).
  The count at `L = 2.25 … 3` was still running when this was written; there the zero sets rest on the links and the grid of starts.
- Commands, in order: `sage -python continuum.py controls`; `… zeros cont_zeros.jsonl 1.0,1.25,…,3.0`;
  `… patch cont_zeros.jsonl cont_zeros_patched.jsonl`; `… err cont_zeros_patched.jsonl cont_err.jsonl`;
  `LS=1.0,…,2.0 … count cont_zeros.jsonl cont_count_a.jsonl`; `LS=2.25,…,3.0 STEP_B=0.12 STEP_E=0.25 … count
  cont_zeros_patched.jsonl cont_count_b.jsonl`. A first version at `dps = 60` (`cont_zeros_v1_dps60.jsonl`, `L = 1, 1.25, 1.5`)
  was too slow and was stopped; its zeros are zeros of the second version to `4·10⁻²⁹`.

**Result.**

| L | non-real zeros of `Ξ_L` | `E_rem` | `E_rem · e^{2L}` | lowest `|t₀|` | chain: `Re t₀` from … to | highest `Im t₀` |
|---|---|---|---|---|---|---|
| 1.0 | 12 | 0.313 | 2.31 | 30.6 | 23.6 … 31.3 | 22.3 |
| 1.25 | 20 | 0.176 | 2.14 | 49.0 | 31.2 … 50.7 | 47.3 |
| 1.5 | 36 | 0.117 | 2.34 | 79.2 | 41.1 … 83.0 | 90.3 |
| 1.75 | 60 | 0.0688 | 2.28 | 128.5 | 53.8 … 136.5 | 163.6 |
| 2.0 | 100 | 0.0415 | 2.27 | 209.9 | 70.1 … 220.7 | 287.5 |
| 2.25 | 164 | 0.0243 | 2.19 | 343.8 | 91.1 … 363.3 | 495.8 |
| 2.5 | 272 | 0.0147 | 2.19 | 564.3 | 118.0 … 597.2 | 844.5 |
| 2.75 | 448 | 0.00883 | 2.16 | 927.6 | 152.6 … 981.5 | 1425.9 |
| 3.0 | 744 | 0.00543 | 2.19 | 1526.3 | 196.9 … 1618.0 | 2393.1 |

- **The error falls at every step, as `2.2 e^{−2L}`** (the heuristic of C3 (iii)(a)). The refuting result did not occur.
- The zero counts at `L = 1 … 2` are the receipt's large-`N` off-circle counts (12, 20, 36, 60; 100 at `N = 384`), and the lowest
  and highest zeros agree with `remove.jsonl`'s moved roots.
- The non-real zeros form one chain from the axis near the crossover (`Re t₀ = 4.2 e^{2L}` at `L = 1`, `4.0 e^{2L}` at `L = 3`)
  up to its highest point (`Im t₀ = 3.0 e^{2L}` at `L = 1`, rising to `5.9 e^{2L}` at `L = 3`); every one has
  `|t₀| ≥ 3.78 e^{2L}`.
- **The finite-`N` cells above (0.024–0.048) are not the limit.** At fixed `L` the continuum error is larger (0.117, 0.069, 0.041
  at `L = 1.5, 1.75, 2`). Reading, not checked: at finite `σ` each double root at `−1` contributes `cos²(σt/2)`, of the opposite
  sign to the removed product's error, and the two cancel near one `N`; that is the non-monotone dependence on `N`.

**What it settles and what it does not.**
- Part (a) of C3's open input holds in the tested range with a clean law: the removed zeros' contribution goes to zero.
- Part (b) is untouched, and this test cannot touch it: for `L ≤ 3` the chain sits below height 2400, where the zeros of `Ξ` are
  known to be real, so by Rouché `Ξ_L` has no other non-real zero there. The count confirms it and says nothing new about `Ξ`.
- So the door's hypothesis for this family is: RH, and (a). Under RH the family converges to `Ξ`; if `Ξ` had an off-line zero,
  `Ξ_L` would keep one near it (Hurwitz), it would be divided out, and the limit would not be `Ξ`. The circle roots are there
  because the others were deleted; nothing in the construction forces a root onto the circle. It is a concrete restatement with a
  computable half, not a mechanism. A mechanism would be an a-priori reason that `Ξ_L` has no non-real zero off the chain; the
  only candidate for one in this folder is C4.

## Unsure
- The deficit formula is a heuristic. It matches the receipt, but I have not proved it.
- The C3 errors depend on `N` non-monotonically at fixed `L` (`L = 1.5`: 0.047, 0.044, 0.075 at `N` = 128, 192, 256), so
  whether `E_rem → 0` is open.
- The C4 NNLS fits always chose a single `η`, which may be a solver artefact.
