# horn_levinson -- proposal (registered 2026-11-04, before any computation)

Tom: "gabriels horn buddy.." and "Levinson check first" (hints register H96, built on H95: Witten, arXiv:2611.05051).
Nothing below has been computed. No new eigenvalues are computed: the run reads the `horn_dissolve` receipt only.

## What the author had seen before writing this (disclosed, because it informs the predictions)
* `compute/receipts/2026-11-03_horn_dissolve/RESULTS.md`, `RUN.md`, `proposal.md`, `criteria.json` (first rows), and the scripts
  `compute/sage/horn_dissolve/smooth.py` and `analyze.py` (read end to end). **`tables.md` was not read.**
* From RESULTS.md: with c0 = 1/2, RMS D_256 = 0.303 on R in [6, 24] against the regular-ladder floor 1/sqrt(12) = 0.289. If all
  the excess variance were a constant offset, |offset| <= sqrt(0.303^2 - 0.289^2) = 0.09: so a constant c0 near 1/2 at n = 256 is
  already suggested. RESULTS.md also says the PSL2(Z) side alone does not decide c0 (mean S_inf on [6, 24]: -0.001 at c0 = 1/2,
  +0.249 at 1/4; on [2, 30]: -0.208, +0.042).
* A mental estimate, no code: at n = 256 the first box state r_1 = 0.7952 and the closed form B^lim (horn_dissolve proposal) with
  Re psi(1+ir) and Re zeta'/zeta(1+2ir) replaced by their r -> 0 values give F_0(r_1) ~ 1.0, i.e. c_1 ~ 1/2. Rough; not a number
  used anywhere.

## Question
In the dissolving ladder of the (2,3,n) orbifolds, is the threshold (zero-mode) constant of PSL2(Z)'s trace formula,
c0 = (1/4)(1 - phi(1/2)) = 1/2 (phi(1/2) = -1; Iwaniec Thm 10.2's parabolic term, recalled, not checked), a constant of the cusp,
visible state by state as the Levinson statement F_0(r_k) = k (the regularised phase count hits the integer k exactly at the k-th
box state), down to the first rung and at every n? Or is it carried by the ladder's slide to threshold (r_1 ~ pi/log(2n/pi^2) -> 0),
so that the per-state constant moves near threshold or with n? Alternatives on record: c0 = 1/4 (horn_dissolve's alternative) and
c0 = 0 (no threshold term).

Why this is the horn reading of Witten (H96): a zero mode enters the eta-invariant as a full unit (sign(0) = +1, his (2.17)), i.e. as
1/2 in the APS index I = int Phi - eta/2; in the cusp the would-be zero mode is the constant term y^{1/2}(1 + phi(1/2)) = 0 at r = 0,
excluded, and Levinson's count carries the half. If the half is a property of the cusp, it is in every box state's position.

## Definitions (all smooth laws exactly as `analyze.py` of horn_dissolve: grid h = 0.002, Simpson cumulative integrals)
* F_0(R) := [W_n - W_inf](R) + M(R) + (R/pi) log 2 + (1/pi) int_0^R Re psi(1+ir) dr = B_n^ex(R) of horn_dissolve with c0 = 0
  (W_n = 2 int K_n, K_n from `smooth.py`; M = 2 int c, c = -(1/4pi) Re phi'/phi(1/2+ir) from `smooth_tables.npz`).
  F_0^Gamma: the same with M replaced by its Gamma part only (`Mnozeta` of analyze.py).
* Box states of X_n = Delta(2,3,n)\H: the Neumann-sector eigenvalues r > 0 of `eigenvalues.json` minus the persisting even Maass
  forms. Matching rule (fixed now): for each even Maass r_M <= 30 of `maass_psl2z.json`, in increasing order, the not-yet-used
  Neumann eigenvalue nearest to r_M + 1.6 r_M^2/n^2 (1.6 = horn_dissolve's median shift coefficient, E2b) is marked persisting; it is
  flagged "unmatched" if that distance exceeds 0.05 + r_M^2/n^2. The same rule on the Dirichlet sector with the odd Maass list.
  lambda_0 = 0 is not a box state.
* k = 1, 2, ...: the index of box states in increasing r (all box states counted, including those excluded below).
* Per-state Levinson constant: c_k := F_0(r_k) - k + 1/2. The prediction c_k = 1/2 is F_0(r_k) = k. (Derivation of the 1/2: for a
  ladder with F_0(r_k) = k - 1/2 + c0, the staircase N_box(R) - F_0(R) has mean -c0, which is the trace formula's convention
  N = smooth + fluctuation with mean-zero fluctuation.) c_k^Gamma: the same with F_0^Gamma.
* Position statistics use box states with r_k <= 24 (the horn_dissolve verdict window) and at distance >= 0.25 from every
  persisting form (avoided crossings); R <= 30 reported alongside.
* Estimators per n: c_hat(n) = median of c_k; c_stair(n) = -mean_{R in [6,24], step 0.01} (N_box(R) - F_0(R)); c_1, c_2 (first two
  rungs, always reported even if near a persisting form); SD and IQR of c_k; SD of c_k^Gamma.

## Registered criteria (thresholds fixed now)
* L0 (reproduction; method check): recomputing horn_dissolve's RMS D_n on [6, 24] at c0 = 1/2 from `eigenvalues.json`,
  `maass_psl2z.json` and `smooth_tables.npz` reproduces `criteria.json` "r24" to 1e-9 for all 14 n. Also: at most 2 even Maass
  forms flagged unmatched at each scored n. Failure = method error, nothing claimed.
* L1 (the Levinson constant): c_hat(n) in [0.45, 0.55] for each scored n in {96, 128, 192, 256}.
* L2 (the threshold): |c_1 - 1/2| <= 0.10 and |c_2 - 1/2| <= 0.10 for each scored n, and max - min of c_1 over the scored n <= 0.10
  (the half does not move as r_1 slides toward 0).
* L3 (the phase includes zeta; reported, not in the verdict): SD(c_k) <= 0.7 SD(c_k^Gamma) at n = 192 and 256.
* L4 (no threshold term in the odd sector; reported, not in the verdict): no unmatched Dirichlet eigenvalue with r <= 24 at the
  scored n (the odd sector has no box states).
* Verdict: POS if L0 passes and L1 and L2 hold. NEG if L0 passes and either c_hat(n) is outside [0.35, 0.65] for at least 2 of the 4
  scored n, or |c_1 - 1/2| > 0.20 for at least 2 of the 4 (the half is absent, or carried by the slide). MIXED otherwise.
* Exploratory, not scored: c_k against r_k for every n >= 24 (matching unreliable below 96, flagged); c_hat and c_1 against
  1/log n (a drift law if any); c_stair vs c_hat.

## Expectation stated before running
L1 POS (informed by the RMS bound above). L2 uncertain: the first rung sits where Re psi(1+ir) and Re zeta'/zeta(1+2ir) are
largest relative to the count, and where the box is shortest relative to its wavelength; a drift of c_1 like 1/log n would make
L2 fail and say the ladder's slide carries the half.

## Not claimed
Anything about positivity (`PositivityDescends`, `HornPositivity`), the hyperbolic terms, or a Lean statement. The Iwaniec constant is
recalled, not checked against the book. Float64; eigenvalues as certified by horn_dissolve's V1/V4 only.
Script: `compute/sage/horn_levinson/horn_levinson.py` (written after this proposal is committed). Cap 60 min.
