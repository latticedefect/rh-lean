# VERDICT: fold test v2: the lattice form on the Weil cone, with the photon removed (2026-11-02)

Tom: "do the big test", "dimensions"; on v1: "you didn't do it properly", "there was more to this earlier in the conversation"
(light along [111] = the photon, the Wick rotation, the magic angle / mass gap, "the photon is -1", the cascade 8 -> 16 -> 24 of
Viazovska's kernels). Supersedes `../fold_test/` (v1 compared the forms on data outside the Weil cone and with the photon in, so its
"W < 0" was forced by the test data; see the note added there). Python 3.9 stdlib, `/usr/bin/python3 -I fold2.py out.txt`
(4 s) and `fold2_wide.py out_wide.txt` (`fold2_lib.py` is the head of `fold2.py`). Nothing installed, nothing outside this folder.

## 1. The exact fold (proved on paper, checked numerically)

Self-dual lattice `L_D`, `Theta(s) = Sum_v e^{-pi s |v|^2}`, `Theta(1/s) = s^{D/2} Theta(s)`. Fold to the line (x = log s):
`theta_D(x) = Theta(e^x) e^{xD/4}` (even in x), `P_D[g] = Int theta_D(x) g(x) dx` (the lattice sum of the radial datum whose
Mellin data is g, as in v1's mixture cone). Split `theta_D = e^{xD/4} + e^{-xD/4} + R_D`. Then `R_D^(t) = Lam_D(D/4 + it)`
(real on the unitary line), with `Lam_D(w) = pi^{-w} Gamma(w) Z_D(w)`, so

    P_D[g] = ghat(iD/4) + ghat(-iD/4)            (the photon: f(0) + fhat(0))
           + (1/2pi) Int ghat(t) Lam_D(D/4 + it) dt.

Weil cone `g = h * h~`: `ghat = |hhat|^2 >= 0` on R. Photon-free: `hhat(+-iD/4) = 0`. So **on the photon-free Weil cone the
folded lattice form is the multiplier `Lam_D(D/4 + it)`**, and its signature is the sign pattern of that one real function.
Check (Parseval, photon-free Gaussian pair): position side = spectral side to 10 digits for E8 (-14.92400808), Z^1, E8+E8.

## 2. The ladder (`out.txt`, reliable for t < 16; double precision floor ~1e-11 beyond)

| lattice | D | Lam_D(D/4) | sign changes of Lam_D(D/4+it), t < 16 | form on photon-free Weil cone |
|---|---|---|---|---|
| Z | 1 | -7.954 | 7.08, 10.53, 12.53, 15.23 (= gamma_n/2, zeros of zeta) | indefinite, exactly at the zeros |
| Z^2 | 2 | -3.900 | 6.03, 10.23, 12.98, 14.12 (zeros of L(chi4) and zeta) | indefinite, exactly at the zeros |
| Z^4 | 4 | -1.765 | 4.53, 9.07, 13.58 (= pi k / ln 2, the 2-adic factor 1 - 4^{1-w}) | indefinite |
| Z^8 | 8 | -0.333 | 1.93, 7.18, 10.98 (2-adic factor 1 - 2^{1-w} + 2^{4-2w}) | indefinite |
| **E8** | 8 | **-5/6** | **none** | **negative definite: Lorentzian, signature (1, -)** |
| E8+E8 | 16 | +1/60 | none | positive definite (Euclidean, no flip) |
| **Leech** | 24 | -0.1472 | **none** (numerical, t < 16) | negative definite (Lorentzian), numerically |

Continuous ladder `theta3^D`, D = 0.5 .. 10: indefinite at every D (first sign change slides from t = 7.9 at D = 0.5 to 0.85 at
D = 9, then the centre value changes sign at D ~ 9.25). The odd lattices never give a definite form; the even unimodular ones do.

## 3. What it says (Tom's picture, exactly)

* **At E8 the Wick rotation is a theorem.** P_8 has one positive direction, the photon `2 hhat(2i)^2` (light along the diagonal),
  and is **negative definite on everything photon-free** in the Weil cone: `-P_8` is a Euclidean norm there. That is the Hodge
  index shape (1, n) Tom asked for, unconditional. Proof: `Lam_8(w) = 240 (2pi)^{-w} Gamma(w) zeta(w) zeta(w-3)`; on Re w = 2,
  `zeta(2+it) != 0` (Euler product) and `zeta(-1+it) != 0` (functional equation to zeta(2-it)), so `Lam_8(2+it)` is real,
  continuous and never 0, hence has the sign of `Lam_8(2) = 10 zeta(-1) = -5/6`. **The sign is zeta(-1) = -1/12.**
* **The cascade alternates:** the Eisenstein sign on the unitary line is the sign of `zeta(1 - D/4)`: zeta(-1) < 0 (E8, Lorentzian),
  zeta(-3) = +1/120 > 0 (E8+E8, Euclidean), zeta(-5) = -1/252 < 0 (Leech, Lorentzian; the cusp part L(Delta) has the same sign at
  the centre: computed `L(Delta, 6) = 0.792123`, literature 0.792122). So 8 and 24 carry the flip, 16 does not.
* **Shrinking D:** the photon-free form stays definite only at the even unimodular rungs. Going down to D = 2, 1 it becomes
  indefinite, and the sign changes sit exactly at the zeros (Z^1: gamma_n/2; Z^2: zeta and L(chi4)). At D = 1 the multiplier is
  Riemann's Xi itself: P_1 photon-free is `(1/2pi) Int |hhat|^2 Xi-type(t) dt`, and the Weil form's spectral measure is the zero
  set of that same function.

## 4. Where the wall is, now (no overclaim)

The E8 definiteness is free because the unitary line Re w = 2 lies where zeta(w) and zeta(w-3) are zero-free for elementary reasons.
E8's zeros sit on Re w = 1/2 and 7/2 (Tom's 1/8, 7/8 after s = w/4; 7/2 = the spin axes), 3/2 away on each side. **RH is equivalent
to: Lam_8(sigma + it) != 0 for 1/2 < sigma <= 2**, i.e. the definite (Wick-rotated) regime extends from the unitary line all the
way out to the zero lines. The fold does not do that slide; it is the open step, in the E8 frame.

## 5. Lean candidates (statements only, Gate A)

1. `E8 Hodge index`: for every even h with hhat(2i) = 0, `P_8[h * h~] <= 0`, with equality iff h = 0; photon direction positive.
   Needs: the fold identity (Mellin of E8 theta, partly in `DLadder`/`E8Absorption`), `zeta(2+it) != 0`, the functional equation.
2. `rh_iff_e8_slide`: RH <-> Lam_8 has no zeros with 1/2 < Re w <= 2.

## 6. Caveats

Double precision; sign tables reliable for t < 16 (the Z^1 zeros match gamma_n/2 to 0.03 up to there, drift at t ~ 18).
E8 and E8+E8 definiteness for all t are proved in 3 (no numerics needed). Leech for all t is **not proved**: numerically negative
for t < 16; beyond, the Eisenstein part (relative size ~ (t/2pi)^{5.5}) is expected to dominate the cusp part, not shown.
The magic-function kernels were not used as windows here: the photon-free form at E8 is already definite, so any photon-free
Weil-cone window (magic or not) gets the same sign; the magic b is not in the Weil cone (P_8(b) = 0, v1).

## 7. E8 on both sides: the 3/2 shift as the bridge U (Tom: "we have e8 on both sides", "yes") — `bridge.py`, `bridge_osc.py`

Absorption side: `W(h) = Sum_rho |hhat(gamma)|^2` (414 zeros of zeta). Hodge side: the folded E8 form, theta only, after
`U h = e^{3x/2} h` (moves the zero line Re w = 1/2 onto the E8 unitary line Re w = 2; `(Uh)^(2i) = hhat(i/2)`, so a zeta-photon-free
window has zero E8 photon, exactly): `-P_8(Uh) = (1/2pi) Int |hhat(t - 3i/2)|^2 |Lam_8(2+it)| dt > 0`.
Generalized eigenvalues of W against -P_8 U on photon-free windows (`out_bridge_osc.txt`, `h = e^{-x^2/2 sigma^2} cos(omega x)`,
sigma = 0.35, omega = 0..18): **from 1e-7 to 1.2e7**; diagonal ratio W/(-P_8 U) = 6e-6, 7e-3, 7.9, 2.0e3, 1.1e5, 3.7e6 at
omega = 0, 3, 6, 9, 12, 15 (Gaussian windows, `out_bridge.txt`: 1e-30, they never reach the zeros). The c = -3/2 shift gives the same.
**Not proportional, by 13 orders.** Reason, exact: both forms are diagonal in t; W's spectral measure is the point masses at the
zeros (the log-derivative -Lam'/Lam), the E8 Hodge side's is the smooth weight |Lam_8(2+it)| (Lam itself), which decays like
e^{-pi t/2} while the zeros get denser. No shift or multiplier U turns Lam into Lam'/Lam. Verdict: the 3/2 shift is NOT the
Hodge realisation; a bridge U must carry the logarithmic derivative (that is where the zeros enter).
