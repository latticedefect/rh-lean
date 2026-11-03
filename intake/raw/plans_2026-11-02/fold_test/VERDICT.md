# VERDICT: does the lattice-Poisson positivity survive the fold to the Weil form? E8 and every rung D = 1, 2, 4, 8, 16 (2026-11-02)

Tom: "do the big test" (fold of the E8 lattice measure to the 1D Weil form), extended: "run the same fold test on EVERY rung of the lattice ladder".
Numerical test (Python 3.9 stdlib, `/usr/bin/python3 -I`; no numpy/mpmath, nothing installed, no Lean, no `lake build`, nothing written outside this folder).
Files: `fold_lib.py` (gamma/digamma/zeta/Hurwitz, L(chi4), zero lists, r_D, Z_D, log-derivative coefficients), `step1..step7_*.py` with `step*_output.txt`,
`zeros_zeta.json` (414 zeros of zeta, 0 < gamma < 700, copied from `../magic_weil`), `zeros_chi4.json` (57 zeros of L(s,chi4), gamma < 110, computed here),
`magic_profiles.json` (copy of `../magic_weil/profiles.json`). Reproduce: `cd` here, then `/usr/bin/python3 -I step1_check_lattice_data.py` ... `step7_gaussians.py` (about 30 s in all).

## One line

**(b), at every rung D = 1, 2, 4, 8, 16, including the two rungs (D = 1, 2) where the zeros sit on the unitary line.** The lattice form `P_D` and the folded Weil form `W_D`
are *not* the same quadratic form, and they are not even comparable: `P_D >= 0` always (a sum of squares at lattice shells), `W_D` takes both signs at every D (for test data
that are positive in the lattice sense), and `P_D = 0 < W_D` exists. The difference is located exactly, in four named places (section 4), and it does not shrink as D decreases:
the gap `2P_D - W_D` stays of the size of `2P_D`, its composition moves from "primes" (D = 16) to "archimedean" (D = 1), and the *depth of the Weil violation relative to P grows* as D shrinks (section 6).
Nothing in the fold carries positivity from `Theta_D > 0` to `Sum_rho ghat(gamma) >= 0`, and D = 1 (where the Weil form is RH itself) is no exception.

## 1. The exact fold (dictionary)

Lattice `L_D` (Z^D, D = 1,2,4; E8; E8+E8), self-dual, counts `r_D(m)`, `m = |v|^2` (verified against brute force: `step1_output.txt`),
`Z_D(w) = Sum_{v != 0} |v|^{-2w} = Sum_m r_D(m) m^{-w}`, `Lam_D(w) = pi^{-w} Gamma(w) Z_D(w)`, `Lam_D(D/2 - w) = Lam_D(w)`, poles only at `w = 0, D/2`:

| D | `Z_D(w)` | zeros of `Lam_D` in the strip (all located here) | `Z'/Z = a0 + Sum_x a(x) x^{-w}` |
|---|---|---|---|
| 1 | `2 zeta(2w)` | `w = rho/2`, Re = 1/4 (the unitary line, D/4) | `a0 = 0`, `x = n^2`, `a = -2 Lambda(n)` |
| 2 | `4 zeta(w) L(w, chi4)` | zeros of zeta and of L(chi4), Re = 1/2 (= D/4: the two lines merged) | `-Lambda(n)(1 + chi4(n))` |
| 4 | `8 (1 - 4^{1-w}) zeta(w) zeta(w-1)` | `rho` (Re 1/2), `rho+1` (Re 3/2), **and** `w = 1 + i pi k/ln 2`, k != 0 (Re 1 = D/4) | `-Lambda(n)(1+n)` and `+ln4 * 4^j` at `x = 4^j` |
| 8 | `240 2^{-w} zeta(w) zeta(w-3)` | `rho`, `rho+3` (Re 1/2 and 7/2; s = 2w: Re s = 1, 7) | `a0 = -ln 2`, `-Lambda(n)(1+n^3)` |
| 16 | `480 2^{-w} zeta(w) zeta(w-7)` | `rho`, `rho+7`, **and real zeros `w = 3, 5`** (trivial zeros `w-7 = -4, -2` of zeta not cancelled by `Gamma(w)`) | `a0 = -ln 2`, `-Lambda(n)(1+n^7)` |

(The real zeros at D = 16 and the 4-factor zeros at D = 4 were *found by the numerical check*: with them left out the explicit formula failed by exactly `Phi(3)+Phi(5)` at D = 16;
with them in, zero side and arithmetic side agree to 1e-11 to 1e-15 at every rung and for every family below. This is also a completeness check of the zero lists.)

Radial datum on R^D: `f(x) = F(|x|^2)`, positive definite (`f = h * h~`, `fhat = |hhat|^2 =: G >= 0`). `Phi_f(w) := pi^w M_F(w)/Gamma(w)`, `M_F(w) = Int F(u) u^{w-1} du`.
Facts used (all checked numerically): the radial Fourier transform gives `Phi_G(w) = Phi_F(D/2 - w)`; `Phi(0) = F(0) = f(0)`, `Phi(D/2) = G(0) = fhat(0)`; dilation `f(lam x)` gives `Phi(w) -> lam^{-2w} Phi(w)`;
the fold of the lattice sum is `M_F(w) Z_D(w) = Phi_F(w) Lam_D(w)`.

**The two forms in one frame** (`phi~(w) = Phi(w) + Phi(D/2 - w)`, contour `Re w = c > D/2`):

* Lattice (Poisson): `2 P_D[f] = [Phi(0) + Phi(D/2)] + (1/2 pi i) Int_c phi~(w) Lam_D(w) dw = [f(0) + fhat(0)] + Sum_{m>=1} r_D(m) (F(m) + G(m))`, with `P_D[f] = Sum_v f(v) = Sum_v fhat(v) >= 0`.
* Weil (derived here for the Gamma(w) factor, poles at 0 and D/2, primes from `-Z'/Z`; verified):
  `W_D[f] := Sum_{rho} Phi_f(rho) = [Phi(0) + Phi(D/2)] + A + Pr`, with
  `A = (1/2 pi) Int phi~(D/4 + it) (Re psi(D/4 + it) + a0 - ln pi) dt`, `Pr = Sum_x a(x) K(x)`, `K(x) = (1/2 pi i) Int_c phi~(w) x^{-w} dw`.

So **the pole terms are identical** (`f(0) + fhat(0)`), and the two forms differ only in the kernel multiplying `phi~`:
`Lam_D(w)` (value; positive Dirichlet coefficients `r_D`; the `Gamma` factor cancels against the `1/Gamma(w)` in `Phi`) versus `Lam_D'/Lam_D(w) = -ln pi + psi(w) + a0 + Sum a(x) x^{-w}` (log-derivative; archimedean `psi`; prime coefficients of the **opposite sign**).
`2 P_D - W_D = (1/2 pi i) Int_c phi~(w) [Lam_D(w) - Lam_D'(w)/Lam_D(w)] dw`.

**The quadratic (Q-) frame, literally as asked:** `q(u)` = radial profile of `hhat`; `P_D(q) = Sum_m r_D(m) q(m)^2`; fold to the zero lines by `ghat(gamma) = M_q(rho)`,
`W_D(q) = Sum_rho |M_q(rho)|^2` (both lines, both signs of gamma, real zeros once; `step6`). For D = 8 these are the two copies of zeta (lines Re w = 1/2, 7/2), merged at D = 2.

## 2. What was computed

* `step1`: r_D vs brute force (D = 1, 2, 4, 8) and vs the E8+E8 count (D = 16); `Z_D` closed forms vs Dirichlet series (1e-6 .. 1e-14, limited by series truncation); `L(1, chi4) = pi/4`, `L(2, chi4) = Catalan`; zeros of `L(s, chi4)` (6.0209, 10.2438, 12.9881, ...; 57 below 110, matching the Riemann-von Mangoldt count); log-derivative coefficients vs numerical `d/dw log Z`.
* `step2` (L-frame, Matern family `F = (1 + lam^2 u)^{-N}`, `N = D/2 + nu`, positive definite, `G` = K-Bessel): Poisson check (`Sum_v f = Sum_v fhat`, 1e-14); zero side (414 zeta zeros, 57 chi4 zeros, 4-factor zeros k <= 66, real zeros) **vs** pole + A + Pr: agree to <= 5e-12 for D = 1, 2, 4, 8, 16 at six dilations each.
* `step3` (ν = 2,3,4,6; 120 dilations): term tables, sign changes of W, range of W/2P.
* `step4`/`step5` (the **mixture cone**, the cleanest frame): `g` even and `g >= 0`, `f_g = Int e^{-pi s|x|^2} s^{D/4} g(ln s) ds/s` (a positive mixture of Gaussians; `fhat = f`), `g = N(x-a) + N(x+a)`, `sigma = 0.15` (also scans in sigma). Here `Phi(w) = Int e^{-x(w-D/4)} g(x) dx` (entire, Gaussian decay), `phi~ = 2 Phi`, `K(x) = 2 x^{-D/4} g(ln x)`, i.e. exactly the textbook Weil formula for `g`; and `P_D = Int Theta_D(s) s^{D/4} g(ln s) ds/s > 0`. Zero side vs explicit side agree to <= 5e-14 at every a and D shown.
* `step6` (Q-frame): null vector, Gram comparison, D = 8 magic function. `step7`: dilated Gaussians and Gaussian x polynomial at all D.

## 3. Term-by-term tables

**3a. Mixture cone, `sigma = 0.15`, `a = 0.3`** (g = two bumps at ±0.3; `ghat(gamma_1) < 0` at D = 1, 2): P and W side by side.

| D | pole `f(0)+fhat(0)` (both) | A (W only) | Pr (W only, primes) | pole+A+Pr | **W** (zeros) | `K_P = 2 Sum r_D(m) G~(m)` (P only, > 0) | **2P** | W/2P |
|---|---|---|---|---|---|---|---|---|
| 1 | 1.5093 | -2.5584 | -0.0000 | -1.0492 | **-1.0492** | 0.1657 | 1.6750 | **-0.63** |
| 2 | 1.5252 | -2.3640 | -0.0316 | -0.8704 | **-0.8704** | 0.3409 | 1.8661 | **-0.47** |
| 4 | 1.5900 | -2.0164 | -0.0670 | -0.4934 | **-0.4934** | 0.7293 | 2.3192 | -0.21 |
| 8 | 1.8650 | -1.8301 | -0.1005 | -0.0657 | **-0.0657** | 1.1910 | 3.0560 | -0.022 |
| 16 | 3.2602 | -1.0699 | -0.3603 | +1.8301 | **+1.8301** | 3.3203 | 6.5806 | +0.28 |

Same data at `a = 0` (a single Gaussian, `ghat > 0`, the doubly positive corner): `W/2P` = 1.09, 1.10, 1.10, 0.130, 0.448 for D = 1, 2, 4, 8, 16 (`step4_output.txt`).

**3b. Matern family, `nu = 4`, `lam = 1`** (`step3_output.txt`): same terms, no oscillation tuned.

| D | pole | A | Pr | `K_P` | 2P | W (zeros) | where W comes from |
|---|---|---|---|---|---|---|---|
| 1 | 1.9143 | -1.8901 | -0.0380 | 0.2655 | 2.1798 | -1.38e-2 | zeta/2 |
| 2 | 1.7854 | -1.4885 | -0.3449 | 0.5025 | 2.2879 | -4.80e-2 | L(chi4) (zeta: 3e-6) |
| 4 | 1.4935 | -0.8039 | -0.7933 | 0.8459 | 2.3394 | -1.04e-1 | the 4-factor zeros on Re w = 1 (zeta, zeta(w-1): 1e-6) |
| 8 | 1.1160 | -0.2600 | -0.8560 | 0.9720 | 2.0880 | -4.30e-5 | zeta, zeta(w-3) |
| 16 | 1.0014 | -0.0026 | -0.9620 | 1.0011 | 2.0026 | +3.68e-2 | the two real zeros w = 3, 5 (critical zeros: 3e-5) |

Reading the tables:
* **poles**: identical in P and W by construction (`f(0) + fhat(0)`).
* **arithmetic side of P** (`K_P`): positive at every D, `Sum r_D(m)(F+G)(m)`, Laplace-smoothed values of the positive data at the lattice norms.
* **arithmetic side of W**: the primes enter with `a(x) < 0` (D = 4: the `+ln4*4^j` terms are a small positive part, +0.017 of -0.81), so `Pr < 0` at every D and `A < 0` at every D tested; the sum `A + Pr` is, to leading order, **minus the pole term** (`pole + A + Pr = W` is 7e-2 .. 4e-5 of the pole in 3b), while `K_P` is, to leading order, **plus** the pole term (`K_P ~ pole`). So `2P = pole + K_P ~ 2 pole` and `W ~ 0`: the leading-order gap is `2P - W ~ 2 pole`, with opposite signs of the arithmetic side.
* **composition shifts with D** (3b, ν = 4, λ = 1): `A/pole` = -0.99, -0.83, -0.54, -0.23, -0.003 and `Pr/pole` = -0.02, -0.19, -0.53, -0.77, -0.96 for D = 1, 2, 4, 8, 16, i.e. the cancellation `pole + A + Pr ~ 0` is carried by the archimedean term at D = 1 and by the primes at D = 16. (`K_P/pole` = 0.14, 0.28, 0.57, 0.87, 1.00.) This is a statement about this family at this scale, not an invariant.

## 4. Where exactly the fold loses positivity (the four named places)

1. **Kernel.** `P` pairs the test datum with `Lam_D` (a value; Dirichlet series `Sum r_D(m) m^{-w}`, coefficients `>= 0`, no zeros appear anywhere in P: `Lam_D` has only the poles 0 and D/2, so contour shifts of `Int phi~ Lam_D` produce no zero sum). `W` pairs it with `Lam_D'/Lam_D`. This is the whole difference once the test datum and the pole terms are fixed: formula in section 1.
2. **Sign of the arithmetic side.** P: `+ Sum r_D(m) (F+G)(m)`. W: `- Sum |a(x)| K(x)`, plus an archimedean `psi` term that is negative here. Weil positivity is the statement that the poles beat the arithmetic side; the lattice positivity has no such statement because its arithmetic side has the other sign.
3. **Type of positivity.** In the mixture cone (a faithful fold of a positive-definite radial datum, `f = fhat`), `P_D > 0` is *pointwise* positivity of `g` (`g >= 0` against `Theta_D > 0`: `P_D = Int Theta_D(s) s^{D/4} g(ln s) ds/s`); Weil positivity is *Fourier-side* positivity `ghat(gamma) >= 0` at the zeros. A pointwise-positive even `g` has `ghat` with sign changes, so `W < 0` while `P > 0` (table 3a: D = 1, 2, 4, 8). In the quadratic frame the same thing reads: `P_D` is diagonal in position (squares of `q` at the lattice norms `m`, weights `r_D(m)`), `W_D` is diagonal in frequency (squares of `M_q` at the zeros); a function with `q(m) = 0` at every lattice norm has `P = 0` and `W > 0` (section 5).
4. **Where the zeros sit.** Only D = 1, 2 have all zeros on the unitary line `Re w = D/4` of the radial Fourier transform, so that `Phi(rho) = ghat(gamma)` is real. For D >= 4 the zeros are at distance `b = D/4 - 1/2` = 1/2, 3/2, 7/2 from it and `Phi(rho) = ghat(gamma + i b)` is complex: a phase `e^{-i sigma^2 b gamma}` (Gaussian g) which already makes the doubly positive corner `a = 0` produce **W < 0 at D = 8** for `sigma = 0.3` (`W/2P = -4.7e-5`; threshold `sigma* = sqrt(pi/(2 b gamma_1))` = 0.47, 0.27, 0.18 for D = 4, 8, 16); at D = 16 the real zeros at w = 3, 5 add a positive part that is not an RH quantity at all; at D = 4 the 4-factor zeros do the same on Re w = 1.

## 5. Direct counter-tests

* **Null vector (Q-frame), every D** (`step6`, `q(u) = u^2 e^{-u/2} sin(pi u/s)`, `s = 1` for Z^D, 2 for E8 and E8+E8: vanishes at every lattice norm):

  | D | 1 | 2 | 4 | 8 | 16 |
  |---|---|---|---|---|---|
  | `P_D(q)` | 4e-30 | 3e-29 | 1e-27 | 2e-26 | 6e-23 |
  | `W_D(q)` | 16.1 | 35.9 | 516.6 | 1.75e6 | 4.9e15 |

  so there is no inequality `W <= C P`; conversely the plain Gaussians and Gaussian x polynomial of `step7` have `W/P` as small as 1e-17 (D = 8), so no `P <= C W` either (and `W/P` reaches 8e2 at D = 16, where the Re w = 15/2 line weights large u): `W/P` has no bounds in either direction.
* **Non-proportionality on a span** (`step6`): six dilates `u^2 e^{-u/2} sin(a_j u + 0.5)`: the diagonal ratio `P/W` varies by factors 25 (D = 1), 4.7 (D = 2), 5.8 (D = 4), 720 (D = 8), 12 (D = 16) across the family, and `max |corr_P - corr_W|` of the normalised Gram matrices is 1.15, 0.80, 0.53, 0.68, 1.05 (0 would be proportional).
* **D = 8 magic function** (`step6`, as `hhat`): `P_8(ga) = P_8(f8) = P_8(f8hat) = 1.0000` (only the origin survives: `q(2n) = 0`, n >= 1) and **`P_8(gb) = 8e-17`, i.e. 0**: the -1 eigenpart lies in the kernel of the E8 Poisson form, while `W_8(gb) = 2e-11` (Re w = 1/2) and `1.9e-7` (Re w = 7/2) are positive sums of squares. The magic function sits exactly at the degenerate edge of `P_8`. (Grid ends at u = 36.6; q(0) correction added; zeros gamma < 600.)
* **P is lattice-generic.** `P >= 0` uses only Poisson summation and `fhat >= 0`; it holds for every lattice, including two-dimensional forms whose Epstein zeta has zeros off the critical line (Davenport-Heilbronn, from the literature; **not computed or re-checked here**). So `P >= 0` cannot by itself carry information about zero locations. The numerics are consistent with, not a proof of, that statement.

## 6. How the gap scales with D (the key output)

Gap = `Delta_D = 2P_D - W_D = K_P - (A + Pr)` (identical poles cancel).

* **It never vanishes and never becomes small relative to `2P`.** Matern: `W/2P` lies in [-0.11, +0.21] over all 2400 (D, ν, λ) cells of `step3`; `Delta/2P = 1 - W/2P` is therefore between 0.79 and 1.11 there. Mixture cone: `|W/2P|` up to 4.2.
* **Sign.** `P_D > 0` always. `W_D` changes sign at every D: in dilation λ the number of sign changes on `ln lam in [-0.5, 1.2]` is 7-8 (D = 1), 6-7 (D = 2), 15-16 (D = 4 excluding the 4-factor zeros, D = 8, D = 16 excluding the real zeros), matching `(2 gamma_eff/pi) * 1.7` with `gamma_eff` = 7.07 (D = 1: first zero is gamma_1/2), 6.02 (D = 2: first zero of L(chi4)), 14.13 (D >= 4). So the first zero ordinate alone fixes the oscillation of W; it is the explicit-formula oscillation `Sum x^rho`. The gap `Delta` itself changes sign only where `W` exceeds `2P` (mixture cone at `a = 0` for D <= 4, `W/2P = 1.1`); nowhere does it vanish identically.
* **Depth of the violation relative to P grows as D shrinks.** Over the rectangle `a in [0, 1.5]` x `sigma in {0.08, 0.12, 0.2, 0.3, 0.5}` (`step5`): fraction with `W < 0` = 52.5%, 50.8%, 51.8%, 48.2%, 13.8% and `inf W/2P` = -1.61, -1.36, -0.96, -0.78, -0.41 for D = 1, 2, 4, 8, 16 (the infimum sits on the sigma = 0.08 edge of the grid, so it is a lower bound on the depth, not a converged value; D = 16 is protected by its positive real zeros). In the doubly positive corner (`a = 0`, `ghat > 0` on the unitary line) `W/2P` = 4.2 / 4.0 / 3.5 / 1.3 / 1.3 at sigma = 0.08 down to 1.7e-3 / 8e-3 / 4e-2 / 7e-12 / 8e-2 at sigma = 0.5: positive for D = 1, 2, 4, 16, **negative at D = 8** (sigma = 0.3: -4.7e-5) from the off-line phase of item 4.
* **No D-limit helps.** At D = 2 (lines merged) and D = 1 (`Lam_1 = Lam_zeta` at s = 2w, the Weil form is exactly the classical one for `g`) the fold is exactly "Weil for `g`", and still `P_D[g] > 0` for all `g >= 0` while `W_D[g]` is negative for `ghat(gamma_1) < 0` (table 3a: `W/2P = -0.63` at D = 1). The statement `W_1[g] >= 0` for `ghat >= 0` is RH; `P_1 > 0` is `theta_3 > 0`. They are unrelated by the fold.

## 7. Verdict

**(b) at every rung.** The positivity is lost in the fold, and it is lost in the same four places at all D: (1) the kernel changes from `Lam_D` to `Lam_D'/Lam_D` (poles identical); (2) the arithmetic side flips sign; (3) pointwise positivity of `g` (what `Theta_D > 0` gives) is not Fourier positivity of `g` at the zeros (what Weil needs); (4) for D >= 4 the zeros are off the unitary line (phase), plus extra zeros (4-factor at D = 4, real at D = 16). Going down in D removes (4) and merges the lines (D = 2) but leaves (1)-(3), so the gap does not close at D = 2 or D = 1; the dimensional ladder is the same wall at every height.

Not shown, and not claimed: that no other fold (a different test datum map than `h -> Phi_{h*h~}`, or restriction to a cone where `ghat >= 0` is forced, e.g. Fourier eigenfunctions with `Phi(D/4 + it) >= 0`) could relate the two forms; in that cone `P_D > 0` still holds by pointwise positivity of g and `W_D >= 0` is again the RH-equivalent statement, with no formula tying the two (the sign of the arithmetic side is the obstruction).

## 8. Caveats (do not overclaim)

* Double precision. W is a small remainder of O(1) cancelling terms in the Matern family (1e-5 .. 1e-2 of the pole); the explicit and zero sides agree to 5e-12 (worst case, lam = 0.6, D = 1..16), so the signs reported are resolved. Prime/position truncation X = 4000 (tail ~ X^{-4}); arch trapezoid step 0.02, |t| <= 50 (Matern), 12/sigma (mixture).
* Zeros: 414 zeros of zeta below 700 (sign changes of Hardy Z, same finder as `../magic_weil`); 57 zeros of L(s, chi4) below 110; 4-factor zeros to |t| < 300; all assumed simple and on the critical lines (the match of both sides of the explicit formula to 1e-14 is a completeness check at the weights used, not a proof). For D = 1 the effective ordinates are gamma/2.
* Families: Matern (admissible, but W is tiny), Gaussian mixtures with two bumps (cone), oscillatory `u^2 e^{-u/2} sin(a u + phase)`, Gaussians, magic parts. The "grid inf" statements are over these grids only. D = 1 uses N = 1/2 + nu (non-integer N); D odd is the Z lattice (odd) with `Lam_1 = pi^{-w} Gamma(w) 2 zeta(2w)`.
* The Q-frame was not given an independent explicit-formula check (the L-frame/mixture checks validate the zero lists and the formula); the Q-frame `W` uses `|M_q(rho)|^2` at the actual zero, which for D >= 4 is *not* the zero side of a single analytic test function.
* The magic-function Mellin transforms use the stored grid (u <= 36.6), a q(0) tail correction, and zeros gamma < 600 (alias-free to 628).
* The Davenport-Heilbronn remark in section 5 is from the literature and was not verified here.
* No ledger or `LIVE_PROOF.md` entry was written (outside this folder). Suggested one-liner: "2026-11-02 fold test, all lattice rungs D = 1,2,4,8,16: lattice Poisson form P_D vs Weil form W_D identical poles, kernel Lam_D vs Lam_D'/Lam_D; P_D >= 0 always, W_D oscillates in sign at every D (also at D = 1, 2); P_8(gb) = 0 < W_8(gb); gap does not close as D -> 1. NEGATIVE."

## SUPERSEDED (2026-11-02) by `../fold_test_v2/`

This test compared P and W on data outside the Weil cone (g >= 0 pointwise, additive positive-definite f) and with the photon
(pole direction) left in, so the reported "W < 0 at D = 1, 2" is forced by the test data, not a property of the fold. v2 restricts
to the Weil cone g = h * h~, removes the photon, and finds the folded lattice form definite (Lorentzian) at E8 and Leech.
