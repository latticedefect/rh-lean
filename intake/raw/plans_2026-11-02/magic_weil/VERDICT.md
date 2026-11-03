# VERDICT: Viazovska's magic function folded to the Weil form. Does the window maximise the smallest eigenvalue, and does b carry the photon? (2026-11-02)

Tom: "the photon is -1", "I think you'll find it maximizes the first eigenvalue positive so positive", "it should work".
Numerical test only (Python 3.9 stdlib, `/usr/bin/python3 -I`; `mpmath`/`numpy` are not installed, nothing installed). No Lean, no `lake build`,
nothing written outside this folder. `sh scripts/forbidden-scan.sh`: clean. Files: `magic_core.py` (magic function, zeta zeros, linear algebra),
`weil_lib.py` (windows, Weil form, folds), `step1_magic_profiles.py` -> `step1_output.txt`, `profiles.json`; `step2_weil_fold.py` -> `step2_output.txt`;
`step3_variants.py` -> `step3_output.txt`; `zeros.json` (414 zeros, 0 < gamma < 700, same finder as `lp_margin/lpmargin_numerics.py`).
Reproduce: `cd` here, then `/usr/bin/python3 -I step1_magic_profiles.py && ... step2_weil_fold.py && ... step3_variants.py` (about 2 minutes).

## One line

**(i) NEGATIVE as stated; (ii) NEGATIVE as stated.** The Weil Gram on every family I built is positive definite (that part is true, and it is checked from the
arithmetic side as well, not only by summing over zeros), but the magic window does not maximise its smallest eigenvalue: a generic Gabor family beats it
by about three orders of magnitude, an oscillatory non-magic control beats it inside the same fold, and the b part is **orthogonal** to the photon direction
(angle 86-89 degrees), not aligned with it; the +1 part a is the one that carries the photon (angle 24-27 degrees). The residual positive finding is small and generic (section 5).

## 1. The magic function (Lean normalisation, verified)

Built from the same contour integrals as the Lean copy (`SpherePacking/Dim8/MagicFunction/{a,b}/Basic.lean`, `b/Psi.lean`), with
`phi0 = (E2E4-E6)^2/Delta` and `psiI = 128(H3+H4)/H2^2 + 128(H4-H2)/H3^2`, `psiT(z) = psiI(z+1)`, `psiS = -128(H2+H3)/H4^2 + 128(H4-H2)/H3^2`
(`H_i = theta_i^4`; `psiT + psiS = psiI` checked to 1e-15), `u = |x|^2`, and `f8 = (pi i/8640) a - (i/(240 pi)) b` (`g/Basic.lean`).
Write `ga = (pi i/8640) a` (Fourier eigenvalue +1) and `gb = -(i/(240 pi)) b` (eigenvalue -1); `f8 = ga + gb`, `f8hat = ga - gb`.
`step1_output.txt`:

| check | result |
|---|---|
| `f8(0)`, `f8hat(0)` | 1.000000000000001, 1.000000000000001; `a'(0) = -2750.1974166 i = -8640 i/pi`; `b'(0) = 1.7e-13 i` |
| roots `u = 2n`, n = 1..17 | `|f8|`, `|f8hat|` <= 1.3e-18 (n = 1), <= 6e-22 (n >= 2); all at the double-precision floor |
| sign conditions on `u in [0,36]` (3601 points) | `f8 > 0` on `[0,2)`; no `f8 > 1e-15` for `u >= 2`; `f8hat >= -1.2e-21` everywhere |
| purely imaginary `a`, `b` | `max |Im ga|, |Im gb| = 1.9e-17` |
| 8-dim Fourier (Hankel, J_3) at rho = 0.3 ... 2.2 | Gaussian: 1.0000000000; `F ga / ga = +1.0000000000`; `F gb / gb = -1.0000000000` (10 digits) |
| Mellin functional equation `M(s) = eps pi^{4-s} Gamma(s/2)/Gamma(4-s/2) M(8-s)`, `M(s) = int f(r) r^{s-1} dr` | `eps = +1` for `ga`, `-1` for `gb`, to 1e-8 at s = 4.5, 3.5, 4+3i, 2+3i |

Side facts (numerical, not proved): `int ga(r) r^3 dr = M_ga(4) = 0.0666666667 (1/15?)`, `M_gb(4) = 0` (forced by parity).

## 2. The fold, stated precisely

**F1 (the one asked for).** For radial `f(x) = f(r)` on R^8 put `g_f(t) = e^{4t} f(e^t)` (`t = ln r`). Then `M_f(4 + i tau) = int g_f(t) e^{i tau t} dt`, i.e. the Mellin
transform on the 8-dim centre line `Re s = 4` is the Fourier transform of `g_f`. Why this weight: the Fourier transform on R^8 acts on Mellin transforms by
`M_{F f}(s) = pi^{4-s} Gamma(s/2)/Gamma(4-s/2) M_f(8-s)`, which is symmetric about `Re s = 4`, so the unitary line of the radial Fourier transform is `Re s = 4`, and
dilation `f(x) -> f(e^c x)` is the translation `g(t) -> e^{-4c} g(t+c)`. The window is the even part `g_sym(t) = (g(t) + g(-t))/2` (decay `e^{-4|t|}`, smooth),
with `ghat(tau) = int g_sym cos(tau t) dt = Re M_f(4 + i tau)`. The zero ordinate `gamma` is identified with `tau`.

**F1u (robustness variant).** Same with the u-Mellin variable: `g(v) = e^{2v} F(e^v)`, `v = ln |x|^2`, i.e. the F1 window stretched by 2, `ghat_u(tau) = 2 ghat(2 tau)`.
Reason: the E8 Epstein zeta `Z_E8(w) = 240 2^{-w} zeta(w) zeta(w-3)` lives in the u-Mellin variable `w` with zeros at `w = 1/2 + i gamma` and `7/2 + i gamma`, so there the Fourier
variable of the window is the zeta ordinate itself (F1 pairs `gamma` with `2 gamma`).

**F2 (the parity-respecting fold; exact statement, numerically confirmed).** With `e^{i phi(tau)} = pi^{-i tau} Gamma(2 + i tau/2)/Gamma(2 - i tau/2)` the functional equation reads
`M(4 + i tau) = eps e^{i phi} M(4 - i tau)`. So `Z(tau) = e^{-i phi/2} M(4 + i tau)` satisfies `conj Z = eps Z`, `Z(-tau) = eps Z(tau)`: **`eps = +1`: Z real and even; `eps = -1`: Z imaginary and odd.**
Checked: `Im Z/|Z| < 2e-13` for `ga`, `Re Z/|Z| < 1e-13` for `gb` at tau = 3, 7, 14.13, 21.02 (`step2_output.txt` section 2). So in the parity-respecting fold b is an **odd** function of the spectral
variable: it is W-orthogonal to every even window and has zero pole moment, so it cannot carry the pole functional at all. The fold F1 (asked for) is `Re(e^{i phi/2} Z)`, which mixes the parities by
the Gamma phase; all numbers below are for F1 and F1u. The structural point survives in them (section 4).

**Weil form.** Normalisation of `Definitions/Def_RH_Thesis_WeilForm.lean`: `ghat(tau) = int g cos(tau w)`, `M0 = int g e^{-w/2} = ghat(i/2)`,
`W(g) = 2 M0^2 + (1/pi) int_0^inf ghat^2 k - 2 sum_n Lambda(n) n^{-1/2} A_g(log n) = sum_rho ghat(gamma_rho)^2` (both signs of gamma, `x = infinity`).
The magic windows are not compactly supported, so I use the spectral form with the 414 zeros below 700 and report the error:

* **spectral = explicit formula** (`step2_output.txt` section 1; direct side uses no zeros: tau-trapezoid + primes n <= 6000/30000): relative difference `2.8e-14` (Gaussian), `3.2e-7` (ga; the
  residual is the prime-comb truncation, it shrinks with the cutoff: `5.5e-10 -> 6.7e-12` absolute from n <= 400 to n <= 1500), `4.4e-13` (gb), `4.8e-7` (f8), `3.0e-6` (lag1), `2.3e-6` (ga dilated by e^1).
* **tail beyond 700**: `|ghat(gamma)|` decays like `e^{-3.65 sqrt(tau)}` for ga (predicted by the oscillation of `sin^2(pi r^2/2)`: `e^{-2 sqrt(pi tau)}`, slope -3.54); 99.9999% of `W` comes from the first 5-8 zeros; beyond
  gamma = 540 the computed `|ghat|` is the quadrature floor (1e-17), the tail contributes < 1e-30 of `W`. Trapezoid step 0.0025 (alias-free to tau = 1257; with 0.01 the zeros above ~350 aliased, caught and fixed).
* **truncation to windows `[-L, L]`** (smooth cutoff, i.e. `IsWindow` at level `x = e^{2L}`): relative error in `W`: L = 3: 3e-3; 4: 5e-5; 5: 1e-6; 6: 2e-8; 7: 4e-10 (ga; f8 similar; gb 8e-6 -> 1e-14); pole moment likewise.
  For compact support the prime comb is finite and the spectral form is exact, so L >= 6 gives genuine windows with this accuracy.

## 3. Claim (i): "the magic-function window maximises the smallest eigenvalue of the Weil Gram matrix, and it is positive"

"Smallest eigenvalue" has no unique reading, so four were tested (all with the same fold, same dilation grid, same numerics). `mu_L2` = min over the span of `W(g)/||g||^2` (generalised eigenvalue of the
W-Gram against the L^2-Gram, basis independent); `mu_corr` = smallest eigenvalue of the W-correlation matrix (each member scaled to `W = 1`).

**Positivity: TRUE, but nearly automatic.** Every Gram I formed is positive definite (up to the noise floor ~1e-9 relative; `mu` listed in `step2_output.txt` sections 5-7, `step3_output.txt`). Summed over actual on-line zeros
this is a sum of squares, so it cannot detect a failure of RH; it only measures independence. The non-trivial check is the **arithmetic side**: `step3_output.txt` part A builds the polarised Gram from the explicit formula
(pole + archimedean - prime comb, no zeros) for `n = 3` dilate families (Delta = 0.3) of `gb`, `ga`, `f8`: it agrees with the spectral Gram to `3e-13`, `1.4e-6`, `4e-7` (relative; prime truncation) and is positive definite with
`mu_L2 = 6.76e-4, 4.74e-8, 2.79e-6`.

**Maximality: FALSE in every reading.**

| reading | magic | competitor | outcome |
|---|---|---|---|
| open pool, best n-subset, `mu_L2` (n = 2 / 3) | `gb@-0.3, gb@0`: 5.96e-3 / 6.76e-4 | Gabor wave packets: **2.76 / 2.59** | non-magic wins by x460 / x3800 |
| open pool, best n-subset, `mu_corr` (n = 2,3,4) | 0.647 / 0.155 / 0.0149 | Gaussian + Gabor: **1.0000** (W-orthogonal) | non-magic wins; the mixed pool's optimum contains no magic member |
| same fold, dilates of one seed, best over Delta, `mu_L2` (n = 2 / 3 / 4), F1 | `gb` 3.1e-3 / 6.8e-4 / 4.5e-5; `f8` 7.3e-6 / 2.8e-6 / 5.3e-7; `ga` 3.8e-6 / 2.3e-7 / 7.9e-9 | control `ctl_sin2 = sin^2(pi u/2) e^{-pi u/2}`: **1.2e-2 / 3.6e-3 / 2.5e-3**; `lag5`: 4.9e-3 / 2.0e-4 / 1.3e-6 | the non-magic oscillatory control beats every magic seed; `lag5` beats `gb` at n = 2 |
| same, F1u | `gb` 1.1e-7 / 2.5e-8 / 3.1e-10; `f8` 5.5e-10 / 3.9e-10 / 6.5e-12 | `ctl_sin2`: **2.7e-5 / 2.0e-6 / 6.7e-8** | same ordering (the Gaussian-type Laguerre seeds are ~1e-13 or lower, so magic beats them here) |
| F-orbit pair `(ga + beta gb, ga - beta gb)`, magic = beta 1 | W-corr `lambda_min`: **0.031** (F1), 0.098 (F1u) | max over beta: 0.429 at beta = 0.50 (F1), 0.905 at 3.98 (F1u) | beta = 1 is not the maximiser; `W(f, Ff) = 0` at beta = 0.559, not 1; N-corr max 0.98 at beta = 10 vs 0.0175 |
| single window Rayleigh `W/||g||^2` (F1) | `gb` 2.3e-2, `f8hat` 6.3e-4, `ga` 7.5e-5, `f8` 4.6e-5 | `lag5` 0.43, `lag4` 5.8e-2, `ctl_sin2` 1.6e-2 | `f8` is the **lowest** of the magic four |

**What is real and generic.** (a) Inside the magic plane `span{ga, gb}` the minimal Rayleigh quotient (1.76e-6) sits on `ga` (cos^2 = 0.997) and the maximal one (2.86e-2) on `gb` (cos^2 = 0.81): the -1 part carries the large Weil
eigenvalue, and `gb` gives the best-conditioned dilate families among the four magic seeds. (b) That is the parity effect, not magic: `eps = -1` forces `M_f(4) = 0`, removing the low-frequency content that lies below the first zero (gamma_1 = 14.13), and the
Laguerre-Gauss controls show the same pattern (`lag1, lag3, lag5` beat `lag0, lag2, lag4` in `mu_L2` by factors 4-150 at n = 2, 3; `lag5` rivals `gb`). (c) Conditioning in this fold is controlled by the spectral tail: Gaussian-type seeds have `|ghat| ~ e^{-0.785 tau}`, the magic
seeds `e^{-3.6 sqrt(tau)}` (heavier, from the `sin^2(pi u/2)` oscillation), the oscillatory control heavier still. `W` of every folded window is dominated by the first 1-8 zeros (99% from 1-2), so the family Gram is effectively rank <= ~8 and `mu` below ~1e-9 relative is noise.

**(i) verdict: NEGATIVE.** The smallest eigenvalue is positive; the magic window does not maximise it, under four readings and two folds.

## 4. Claim (ii): "the -1 eigenpart b carries the photon direction"

Photon made precise: pole functional `M0(g) = ghat(i/2)`. The form `A = W - 2 M0 M0^T` is the arch-minus-primes part; photon-free positivity (`W >= 0` on `M0 = 0`) makes `B = -A` Lorentzian (at most one positive
direction), and **the photon is the eigenvector of the pencil `(A, N)` with the negative eigenvalue** (`N` = L^2 Gram). Checked: exactly one negative eigenvalue on every span tested (6 Gaussians, 11 Gabors, 6 dilates each of ga, gb, f8, 10-dimensional
mixed spans), others >= 0 to noise (`step2_output.txt` 8b, 8c; the one exception is the F1u 10-dimensional `(lag0, lag1)` span in `step3_output.txt`, whose second eigenvalue is -2.7e-8 against -132 for the photon, with the L^2 Gram of condition number 3e8: noise). I measure the N-angle between the photon vector and each F-parity member.

| span (F1) | photon eigenvalue | cos^2 (angle) with the **+1** member | cos^2 (angle) with the **-1** member |
|---|---|---|---|
| `(ga, gb)` | -4.24 | **0.839 (23.7 deg)** | **0.00024 (89.1 deg)** |
| controls `(lag0,lag1) (lag2,lag3) (lag4,lag5)` | -5.48, -5.54, -1.76 | 0.709, 0.631, 0.919 | 0.0018, 0.0018, 0.0040 |
| `(ga, gb)`, F1u | -10.85 | 0.799 (26.6 deg) | 0.0045 (86.2 deg) |
| controls F1u | -16.2, -22.9, -10.85 | 0.602, 0.528, 0.653 | 0.024, 0.022, 0.075 |
| 10-dim: 5 dilates of ga + 5 of gb (Delta 0.3), photon share of N-norm | | 0.768 | **0.003** |
| 10-dim controls (lag pairs) | | 0.72, 0.66, 0.77 | 0.016, 0.017, 0.019 |

So b is **less** photon-aligned than the Laguerre `eps = -1` controls, and the +1 part carries the photon. Cause (exact, not numerical): the pole moment in F1 is `M0 = (1/2)(M(4.5) + M(3.5))` and the functional equation gives
`M(3.5) = eps * pi^{1/2} Gamma(7/4)/Gamma(9/4) * M(4.5) = eps * 1.43777 * M(4.5)` (verified: `Mm/Mp = +-1.43777` for all ten eigen-seeds), hence `M0 = (1/2) M(4.5)(1 + 1.4378 eps)`: factor 1.219 for `eps = +1`, **-0.219 for `eps = -1`**
(in F1u the factor is `(1 + 2.0944 eps)`: 1.55 vs -0.55). Numbers: `M0(ga) = 6.89e-2`, `M0(gb) = -1.39e-4`. In the exact parity fold F2 the odd member has zero pole moment and is W-orthogonal to the even sector, so the claim is false there by construction.
(The photon-dominated ratio `R = 2 M0^2/W` is fold-dependent and not a robust measure: F1 `R(ga) = 4.7e4`, `R(gb) = 0.06`; F1u both >> 1 because `W` is tiny; the alignment angle is the robust quantity and it agrees across F1 and F1u.)

**(ii) verdict: NEGATIVE.** If the photon is read as the pole-moment direction (our Lean: pole-moment direction `H`, Weil form `= -B` on `H^perp`), it lies in the +1 sector and b sits almost orthogonal to it (and in F1, `A(gb) > 0`: `b` is the *photon-free* side). I did not test any other definition of "photon".

## 5. Findings worth keeping

* Magic function reproduced to double precision from Lean's definitions (table in section 1); radial Fourier eigen-relations and the Mellin functional equation hold to 1e-8 or better.
* Parity <-> Hardy parity: `eps = +/-1` becomes "real even / imaginary odd" for `Z(tau) = e^{-i phi/2} M_f(4 + i tau)`. This is the exact link between the -1 eigenpart and the odd (Dirichlet) sector of `NaturalHodge.lean`; it points at the odd sector, away from the photon.
* The Gamma ratio fixes how the Fourier sign shows up in the pole moment (`M0 ~ 1 +/- 1.4378`); the `eps = -1` part is pole-suppressed by construction.
* Positive definiteness of the Weil Gram on magic-window families is confirmed from the explicit-formula side (part A), at the stated precision.
* The Lorentzian count (exactly one negative direction of `A`) holds on all spans tested, i.e. the numerics are consistent with photon-free positivity, as they must be.

## 6. Caveats (do not overclaim)

* A positive or negative result on a finite family is evidence about that family, not a proof. The folds are my choices: F1 is the requested one; F1u and the F2 parity statement are the sensitivity checks. Another fold (different weight than `e^{4t}`, different ordinate identification, a phase-corrected window) could change the numbers; the parity/Gamma-ratio mechanism for (ii) is fold-robust within F1/F1u/F2, the ranking in (i) is not exhaustively so.
* "Maximises the smallest eigenvalue" is unconstrained over an open pool (any normalisation-free family can be made W-orthogonal), which is why it fails trivially against Gabor packets; against same-structure seeds (same fold, same dilation set) it still fails (oscillatory control, `lag5`, the beta scan). A normalisation designed around the Cohn-Elkies constraints (`f <= 0` outside `sqrt 2`, `fhat >= 0`) was not tried; the sign conditions are on `f` and `fhat`, which the fold does not map to a simple condition on `ghat`.
* `W` of these windows is 1e-7 .. 1e-12, dominated by the first zeros (14.13, 21.02, 25.01, ...). The test is effectively on the first ~8 zeros; double precision (quadrature floor 1e-17 on `g`, no `mpmath`) resolves `mu_corr` only down to ~1e-9. Zeros: 414 below 700 (Euler-Maclaurin zeta + sign changes of Hardy's Z), same code as `lp_margin`.
* The direct (zero-free) side is limited by the prime-comb truncation (n <= 6000; n <= 30000 for the dilated case): validated to 1e-6 .. 1e-13 relative. For F1u windows of `f(0) != 0` (decay `e^{-2|w|}`) the prime comb converges too slowly to validate (diff against `W ~ 1e-11`); the F1u code path was validated on `ctl_sin2` instead (`2.8e-8` relative).
* Summed over actual zeros, positivity is automatic; the only zero-free positivity evidence is part A (three families of three).
* Suggested ledger entry (not written; `LIVE_PROOF.md` is outside this folder): "2026-11-02 magic-window Weil test: folded `f8 = ga + gb` (F1/F1u) has positive Weil Gram on dilate families (also from the explicit formula, 3 families), but is not extremal (Gabor packets and `sin^2` controls beat it by 10^2-10^3 in `mu_L2`); b is orthogonal to the photon (89 deg), the +1 part carries it, because `M0 ~ 1 + eps * 1.4378`."
