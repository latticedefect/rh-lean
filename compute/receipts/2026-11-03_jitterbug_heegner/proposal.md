# jitterbug_heegner -- proposal (registered 2026-11-03, before any computation)

Tom: "e8, e24, jitterbug and gravity compresses numbers and folds down ... the wick rotation and flip is the photon".
This receipt runs **Proposal P1** of `intake/raw/plans_2026-10-31/thermo_47/NOTES.md` §6.3 (registered there, not run): the second half
of the jitterbug, `2026-10-30_jitterbug` having measured the first half (the unit arc i -> rho). Nothing below has been computed;
no timing probe has been run.

## Provenance: the registration being executed (P1, verbatim from NOTES §6.3 and §5.2)
- Object: `Q_c = x^2 + x y + c y^2`, c in [1, inf) (equivalently t in [1,2), the vertical edge Re tau = 1/2 of the modular fundamental
  domain from rho to i-infinity; `Q_t(u, v-u) = (2-t)(u^2 - uv + c v^2)`, `c = 1/(2-t)`); same Epstein window form with `A = sqrt|D|/(2 pi)`,
  `D = 1 - 4c`, minimum value 1 for c >= 1, so the receipt's normalisation `b(1) = 1` is unchanged.
- Family parameter: c on a 0.25 grid in [1,6], plus the Heegner integers c = 1,2,3,5,11,17,41 (D = -3,-7,-11,-19,-43,-67,-163).
- Arithmetic points: the seven Heegner c (each `Z = w zeta(s) L(s, chi_D)`, h = 1; Baker-Heegner-Stark, T, not formalised).
- "Positivity means: lambda_min of the Gram-generalised eigenproblem of W at the float floor for all registered a; failing means order-one
  negative. Registered prediction from the receipt's pattern: floor at the 7 Heegner c, order-one negative at generic c, positive band
  shrinking like e^{-2a}; a further conjecture (mine, not derived): for x = e^{2a} < c the only lattice values below x are perfect squares
  (y = 0) and values >= c (y = +-1; for integer x the y = +-1 values are c + m(m+1) >= c), so the window cannot yet tell arithmetic from
  generic c, and the generic negativity should switch on only once e^{2a} exceeds roughly c. That is a clean falsifiable consequence of the
  shrinking-band reading, and a test of whether 'arithmetic' or merely 'number of lattice values below x' is what the form detects."
- Cap: 75 minutes (as the receipt).

## Method (unchanged from `2026-10-30_jitterbug/proposal.md`; code `compute/sage/jitterbug/jb_core.py`, imported unmodified)
`Lambda_c(s) = A^s Gamma(s) Z_c(s)`, `Z_c(s) = sum' Q_c(m,n)^{-s}`; kernel `k(tau) = 2 Re psi(1/2 + i tau) + 2 log(sqrt|D|/2 pi)`; pole term
`2 M_0(g)^2`; `b(lambda) = r_Q(lambda)/r_Q(1)` (r_Q(1) = 6 at c = 1, 2 for c > 1); `Lambda_Q` by the semigroup recursion on `mu < e^{2a}`;
`W(g) = (1/pi) int_0^300 ghat^2 m dtau + 2 M_0^2`; basis `(1-u^2)^4 P^{(8,8)}_{2j}(u)`, 2400 w-nodes, 60 tau-nodes per unit; lambda_min = smallest
generalised eigenvalue of (W, Gram). Windows `a`, `J1 = 40 + 30a`, `J2 = 60 + 30a`. Interpreter: `sage -python` (Sage 10.9, as the receipt).
Note: lambda_min is a sign test, not a size. For a positive form it sits at ~0 (high-frequency directions beyond tau = 300); negative means a
direction where the explicit formula's prime side exceeds the archimedean side (an off-line zero of `Lambda_c`, nothing locates it).

## Scored tiers
- **Tier S (scored)**: c in {1, 1.25, ..., 6} (21 points; Heegner among them: 1, 2, 3, 5) plus Heegner c = 11, 17, 41; t = 1 fixed;
  a in {1, 1.5, 2, 2.5}; J1, J2 as above. 24 values of c, 96 runs. Generic set G = the 17 non-Heegner grid points (1.25, 1.5, 1.75, 2.25, 2.5, 2.75,
  3.25, ..., 4.75, 5.25, ..., 6).
- **Tier B (band; registered, not part of the C1/C2 verdict)**: for each Heegner c_H and offsets delta in {0.005, 0.01, 0.02, 0.04, 0.08, 0.16,
  0.32, 0.64, 1.28}: c = c_H + delta, and c = c_H - delta when c_H - delta >= 1 (c_H = 1: plus side only); a in {2, 2.5, 3}; plus the controls
  (delta = 0) at a = 3 for all seven c_H (a = 1..2.5 controls are in tier S).
- **Tier O (onset; registered, not part of the C1/C2 verdict)**: generic c in {1.5, 2.5, 4.5, 7.5, 12.5, 20.5, 33.5}, a in {0.75, 1, 1.25, ..., 3.25}
  (11 values). x = e^{2a} runs from 4.5 to 665.

## Validation (before any scored number is read; results in RESULTS.md; failure of VH1 or VH2 = "method error", nothing claimed)
VH1 (regression against the earlier receipt): the code run at (c, t) = (1, 1) and (2, 1) for a in {1, 1.5, 2, 2.5} reproduces the first-receipt files
`c1_t1.00_a*.json` (D = -3) and `c2_t1.00_a*.json` (D = -7): lambda_min (both J) identical to 1e-9 in absolute terms.
VH2 (prime side at the new discriminants): for c = 3, 5, 11, 17, 41 (D = -11, -19, -43, -67, -163) at a = 2.5 (and a = 3 for c = 41):
`Lambda_Q` from the general-value code equals `Lambda(n)(1 + chi_D(n))` to 1e-9, `U` is a subset of the integers, and `b(n) = sum_{d|n} chi_D(d)`.
VH3 (kernel/gamma factor at the new D): `k_Z = Re psi(1/4 + i tau/2) - log pi + [log(q/pi) + Re psi(3/4 + i tau/2)]` (q = |D|) to 1e-12 at those five D
(duplication formula, the odd-character kernel of `dh_window`).
VH4 (theta side at a new D): at c = 11 and a generic c = 3.7: `Theta(1/y) = y Theta(y)` and `A^s Gamma(s) Z_direct(s)` against the theta integral
at s = 2 + 3i (relative difference <= 1e-8), `Lambda(s) = Lambda(1-s)` to 1e-12.

## Registered criteria (numeric)
Thresholds are those of the first receipt. "Floor" := lambda_min >= -1e-7. "Clearly negative" := lambda_min < -1e-4 at both J (and at a = 2.5 also
< 100 x the most negative Heegner control lambda_min at that (a, J) among the seven Heegner c).
- **C1 (Heegner points)**: at all seven Heegner c and a in {1, 1.5, 2}: lambda_min >= -1e-7 at both J. (a = 2.5 reported against the control; the earlier
  controls drift to ~ -1e-7 there.)
- **C2 (generic c)**: at least two c in G are clearly negative at some a <= 2.5.
- **Verdict (C1, C2)**: POS if C1 and C2; NEG if C1 and every c in G has lambda_min >= -1e-7 at every a <= 2.5 (both J); MIXED otherwise (C1 failed, exactly
  one clearly negative c in G, or only values between -1e-4 and -1e-7). If VH1/VH2 fail: method error.
- Reported statistics (not verdict): number of G clearly negative at each a; number of G with lambda_min < -0.1 at a = 2.5; the Heegner values at a = 2.5.
- **C3 (onset conjecture, tiers S + B + O, all generic c)**: a *violation* is a run with lambda_min < -1e-4 at both J and e^{2a} < c. C3 is POS if there are
  zero violations and at least four tier-O c show a clear onset a*(c) (smallest scanned a with a clearly negative value that stays negative at all larger scanned a)
  strictly inside the scanned range; NEG if there is at least one violation (negativity before x reaches c); MIXED if no violations but fewer than four
  onsets are resolved. Reported: `e^{2 a*}/c` per c (if it varies by more than a factor 10 across c = 1.5 ... 33.5, the "e^{2a} ~ c" scaling is reported as
  not the law even if C3 is POS), and the same for the scored grid.
- **C4 (band width vs a, tier B)**: for each Heegner c_H and side, `delta*(c_H, a)` := smallest tabulated delta clearly negative at both J, for a in {2, 2.5, 3}, scored
  only where the control at (c_H, a) has lambda_min >= -1e-6 at both J; censored (reported as a bound, excluded from fits) if the smallest tabulated delta is already
  negative or no tabulated delta is. For each (c_H, side) with `delta*` defined at all three a: least-squares slope beta of log delta* against a (the e^{-2a} law is
  beta = -2). C4 is POS if at least four (c_H, side) fits exist and their median beta lies in [-3, -1]; NEG if the median is > -0.5 (no shrinking) or < -4;
  MIXED otherwise. Reported: `delta* e^{2a}` and `delta* e^{2a}/c_H` per point.
- Not scored: shape of lambda_min(c) between Heegner points; a > 3; the Q_t(u, v-u) change of variable (a reparametrisation, not a new family).

## Outputs
`RESULTS.md` (verdict first line; one-line suggested `LIVE_PROOF.md` section 8 entry; no edit to LIVE_PROOF.md), `RUN.md`, `tables.md`, `data/` JSON per run,
`data/validate.txt`. Scripts `compute/sage/jitterbug_heegner/`. Any implementation repair after a timing probe is appended below before the registered runs.
Registered file written 2026-11-03 09:06:04 EST; no computation had been run.
