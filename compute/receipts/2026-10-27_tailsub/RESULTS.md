VERDICT: consistent, no content. At the five cached photon levels (p = 5003, 10007, 20021, 50021, 100019) the statement TailSubordinate holds numerically in the reading R_k := R_py/E (and in the literal reading 1/R_py): R_k has no zero in any box with omega = 0.05, 0.1, 0.25 (argument principle, winding -1 = the one pole at s = 1; omega = 0.5 follows by containment), and M_k(omega) = max |1/R_k| e^{-(Im w)^2/2} is bounded by the target's value (ratio to the target 0.99998 to 1.0022 at 5003, within 8e-5 at 10007 and within 1e-6 from 20021 on). This cannot refute or support the statement: the boxes reach height only 4.4 to 5.8, the weight e^{y^2/2} = N^{5/2} makes the statement very slack there, and the max sits at height 0.6 to 1.2. The first zero of zeta*L(chi_-3) (8.04) is reached by the box top only at p about 4.4e7; zeta's (14.13) at p about 2.4e19.

# tailsub -- TailSubordinate at the cached photon levels (quick test), 2026-10-27, branch exp/tailsub

Proposal: `proposal.md` (written before any computation; hash below). Script: `tailsub.py`. Log: `tailsub.log`. Numbers: `results.json`.
Everything in this folder; nothing in new-physics modified (its rows_{5003,20021,50021}.npz read only, sha256 below).

## What R_k is (the identification is mine, not a Lean level)
Lean: `(levels k).R(s) = F - lam^{s-2} Lambda_b(2-s)/(X^s Gamma(s))`, i.e. `R = [M(s) - 6 X^{2-s} Gamma(2-s) L_b(2-s)] / (6 X^s Gamma(s))`, X = sqrt(q)/2pi,
N_k = window = p // 108 = 46, 92, 185, 463, 926, q = p; `R_k -> L(eta0) = zeta*L(chi_-3)` (LevelTower `R_tendsto`), and `levelTower.R k = E * (levels k).R -> L_* = L(eta0)*E`.
The cached Brandt levels are windowed on L_* (checked here: S(n) = 6 b_*(n) for 1 <= n <= N exactly, first mismatch at n = N+1 for all five; S(0) = 9; Fricke
theta(1/y) = y^2 theta(y) to 3e-16), not on L(eta0) (the Lean's hypothetical levels have S(0) = 1). So:
* **A (primary, the Lean's `(levels k).R`)**: R_k := R_py / E, 1/R_k = E/R_py, target 1/(zeta*L(chi_-3)). E = (1+2*4^-s)(1-3^-s+3*9^-s), zeros on Re s = 1/2 only.
* **B (literal)**: 1/R_py, target 1/L_* = 1/(zeta*L(chi_-3)*E). Its target has poles on Re s = 1/2 at the Ward zeros of E (1.16, 2.27, 4.56, 6.80, ...), a distance omega left of the box, so M(omega) grows like 1/omega.
R_py is `Lambda_R/(Y^s Gamma(s))` of `fl_xi_common.py` (Xi_p's R), evaluated by the Lean's M (theta integral on t in [1, 70X], Gauss-Legendre in log t, double precision) and mpmath zeta*L(chi_-3) (dps 15) on the grid. Check against mpmath at 30 digits (`fl_xi_common.Lam_lev`, incomplete Gamma) at s = 0.6+2.3i and 1.5+0.7i at each level: relative difference 1e-15 to 7e-13 (`tailsub.log`, `results.json` mpcheck).

## Table (final run; M_k = max over [1/2+omega, 3] x [0, Y_k] (|y| by conjugation) of |G| e^{-y^2/2}, refined by Nelder-Mead from the 0.01-grid maximum; "target" = same max for the limit function)
| level p | N_k | box height Y_k | omega | zeros of R_k in box | A: M_k | A: target 1/(zeta L(chi_-3)) | A: ratio | A: argmax (Re, Im) | B: M_k | B: target 1/L_* | B: ratio |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | 4.3753 | 0.05 | 0 | 1.480175 | 1.480203 | 0.999981 | (0.55, 0.63) | 8.34626 | 8.32828 | 1.002158 |
| 5003 | 46 | 4.3753 | 0.10 | 0 | 1.355773 | 1.355744 | 1.000022 | (0.60, 0.675) | 4.29151 | 4.28655 | 1.001158 |
| 5003 | 46 | 4.3753 | 0.25 | 0 | 1.082950 | 1.082826 | 1.000114 | (0.75, 0.77) | 1.85749 | 1.85705 | 1.000237 |
| 5003 | 46 | 4.3753 | 0.50 | 0 (containment) | 0.941047 | 0.941046 | 1.000000 | (3.0, 0) | 1.04549 | 1.04547 | 1.000020 |
| 10007 | 92 | 4.7549 | 0.05 | 0 | 1.480203 | 1.480203 | 1.000000 | (0.55, 0.63) | 8.32892 | 8.32828 | 1.000077 |
| 10007 | 92 | 4.7549 | 0.10 | 0 | 1.355747 | 1.355744 | 1.000003 | (0.60, 0.675) | 4.28666 | 4.28655 | 1.000026 |
| 10007 | 92 | 4.7549 | 0.25 | 0 | 1.082833 | 1.082826 | 1.000006 | (0.75, 0.77) | 1.85705 | 1.85705 | 1.000002 |
| 10007 | 92 | 4.7549 | 0.50 | 0 (containment) | 0.941046 | 0.941046 | 1.000000 | (3.0, 0) | 1.04546 | 1.04547 | 0.999999 |
| 20021 | 185 | 5.1090 | 0.05 | 0 | 1.480203 | 1.480203 | 1.000000 | (0.55, 0.63) | 8.32828 | 8.32828 | 1.000000 |
| 20021 | 185 | 5.1090 | 0.10 | 0 | 1.355744 | 1.355744 | 1.000000 | (0.60, 0.675) | 4.28655 | 4.28655 | 1.000000 |
| 20021 | 185 | 5.1090 | 0.25 | 0 | 1.082826 | 1.082826 | 1.000000 | (0.75, 0.77) | 1.85705 | 1.85705 | 1.000000 |
| 20021 | 185 | 5.1090 | 0.50 | 0 (containment) | 0.941046 | 0.941046 | 1.000000 | (3.0, 0) | 1.04547 | 1.04547 | 1.000000 |
| 50021 | 463 | 5.5397 | 0.05-0.50 | 0 | 1.480203 / 1.355744 / 1.082826 / 0.941046 | same | 1.000000 | same | 8.32828 / 4.28655 / 1.85705 / 1.04547 | same | 1.000000 |
| 100019 | 926 | 5.8442 | 0.05-0.50 | 0 | 1.480203 / 1.355744 / 1.082826 / 0.941046 | same | 1.000000 | same | 8.32828 / 4.28655 / 1.85705 / 1.04547 | same | 1.000000 |

Zero count: winding of R_py around the closed boundary of each box (`tailsub.py winding`; phase step per boundary segment <= 0.19 rad, so no aliasing): -1.0000 at every level for omega = 0.05, 0.10, 0.25, i.e. zeros - poles = -1 with the pole at s = 1: **0 zeros**. omega = 0.5: the left edge Re s = 1 passes through the pole s = 1, so the contour is not admissible (the "winding" printed is meaningless); the omega = 0.5 box is contained in the omega = 0.25 box, hence 0 zeros. min |R_py| over each box: 0.0613 (omega 0.05; at (0.55, 1.16), the Ward zero of E at 3), 0.118, 0.269, 0.446 (same at every level from 20021; 0.0611 at 5003). The simple pole of R at s = 1 makes 1/R_k vanish there (set to 0 at the grid point s = 1).
Level error (R_py - L_*) over the box away from s = 1: max 1.3e-2 at 5003 (at the top edge, Re 0.55, height 4.375, relative 1.5e-2), 1.4e-3 at 10007, 1.1e-5 at 20021, and from 50021 on below the grid floor 5.3e-7 (an artefact: at the grid point s = 2 the code evaluates at s + 1e-6i, the comparison is at s); for y >= Y/2: 1.3e-2, 1.4e-3, 1.1e-5, 3.6e-9, 2.0e-11.
Maximum of the weighted deviation |G_k - target| e^{-y^2/2} in reading A: 4.6e-3 (5003, omega 0.05, at (0.55, 1.17), the Ward zero of E at 3), 2.3e-4 (10007), 8.8e-7 (20021), then at the 3e-7 floor.
Other quantities (`results.json`): the argmax is on the boundary of the box in every case (left edge Re = 1/2 + omega for omega <= 0.25, right edge Re = 3 for omega = 0.5); the interior was scanned and no interior value exceeds the boundary maximum beyond the grid resolution (the grid-only boundary maxima in `results.json` `max_on_boundary` sit below the refined maxima by up to 8e-4 relative, which is the 0.01 grid against the refinement, not an interior excess); max of |G| e^{-y^2/2} over y >= 2: 0.268 (A, omega 0.05; 0.18 of M), over the top edge y = Y_k: 6.9e-5 (5003), 1.2e-5, 2.1e-6, 2.1e-7, 3.7e-8 (100019).

## Trend
M_k(omega) is not growing with k: it moves from 1.480175 (5003) to 1.480203 (10007 on) at omega = 0.05 in A, and tracks the target's value to 5-6 digits from 10007 (A) / 20021 (B) on. The only visible deviation is at 5003, omega <= 0.25 (A: -2e-5, +2e-5, +1e-4 relative; B: +0.22%, +0.12%, +0.02%), where the finite-level error (1e-2 at the top left corner) meets the Ward zero of E at 1.16. The deviation falls by factors of about 20 and 260 per doubling of p (4.6e-3, 2.3e-4, 8.8e-7 in the weighted sup norm at 5003, 10007, 20021), a super-polynomial fall consistent with the front law (E = 2C(p) K_{s-1}(4 pi sqrt(p)/108), turning point 0.116 sqrt(p)) says. M_k(omega) grows as omega falls (A: 0.941, 1.083, 1.356, 1.480 for omega = 0.5, 0.25, 0.1, 0.05; B: 1.045, 1.857, 4.287, 8.328, roughly 1/omega as expected). The sup sits at Re s = 1/2 + omega (omega <= 0.25), height 0.63 to 0.77 in A and 1.09 to 1.16 in B (just next to the Ward zero of E at 1.16), and at (3, 0) for omega = 0.5 in A.
Registered expectations (proposal.md): (i) holds (no zero in any box, winding -1); (ii) holds (bounded, converging to the target's value, max at low height, grows with 1/omega in B); (iii) below.

## Height and p at which the box reaches the first zero
Y_k = sqrt(5 log N_k), N_k = p // 108. Zeros of zeta*L(chi_-3) all lie on Re s = 1/2 (RH for these, checked numerically only to the heights known), at distance omega left of the box, so the box never contains them; it reaches them in height.
* Y = 8.0397 (first zero of L(chi_-3)): 5 log N = 64.64, N = 4.1e5, **p about 4.4e7** (p//108 >= 4.1e5).
* Y = 14.1347 (first zero of zeta): 5 log N = 199.8, N = 2.3e17, **p about 2.4e19**.
* For comparison, the Ward zeros of E (on Re s = 1/2: 1.16, 2.27, 4.56 are already below Y at 10007; 6.80, 6.88): Y = 6.80 needs N = 1.0e4, p about 1.1e6 (above the cached 100019, whose Y = 5.84).
The cached boxes reach heights 4.38 to 5.84, below all zeros of zeta*L(chi_-3) (first at 8.04) and below the Ward zeros 6.80/6.88 of E, but above 1.16, 2.27 and (from 10007) 4.56.

## What this test can and cannot show
It shows that, at the five levels we can build, the level R_k (suitably identified) has no zero in the four boxes, and that sup_box |1/R_k| e^{-y^2/2} is a number of size 1 to 8 that agrees with the limit function's value to 4 to 6 digits as soon as the level error is below about 1e-4, so "one M per omega" is not contradicted at these levels and a candidate M(omega) is the target's value M_target(omega) (plus a finite-level excess, +0.2% at the smallest level). It cannot show the statement, for four reasons. (1) The statement is a uniform bound over all k including heights up to sqrt(5 log N_k) -> infinity, and the weight e^{y^2/2} equals N_k^{5/2} at the top edge (1.4e4 at 5003, 2.6e7 at 100019): the statement tolerates |R_k| as small as N^{-5/2}/M there, while the observed top-edge value of |1/R_k| e^{-y^2/2} is 7e-5 to 4e-8; the supremum is decided at heights 0.6 to 1.2 where the level equals its limit to 1e-3 or better; the zero-bearing heights (8.04, 14.13) and the heights at which a level could first deviate from its limit by more than omega are far beyond p = 1e5. (2) The target's own value does not depend on the box's top (e^{-y^2/2} kills everything above y about 3), so the target's M is the same at 5003 and at p -> infinity: the numerics test the finite-level error only through the left-edge/low-height region, not the tail in height. (3) R_k here is R_py/E, an identification, not a PhotonLevel of the Lean's target eta0, and E has zeros in the box heights on the line; the finite-level behaviour near those zeros is the content (A: levels agree with the limit there to 4.6e-3 at 5003 and 8.8e-7 at 20021), but whether the Lean's actual levels (S(0) = 1, window 6b) behave the same is not tested. (4) Five levels cannot show a uniform bound in k; the pattern M_k -> M_target with error falling like exp(-c sqrt p) is the reading, not a proof, and it says nothing about p beyond 1e5. The content of TailSubordinate lies at p far beyond computation (p >= 4e7 before the box even reaches the first L(chi_-3) zero; p >= 1e19 for zeta).

## Run
Command lines (cwd = this folder, worktree .worktrees/tailsub, branch exp/tailsub, main 044198e):
`nice -n 10 sage ../../sage/front_law/build_level.sage 10007 3 14920 > build_10007.log 2>&1` (5 s), `... 100019 4 148360 > build_100019.log` (86 s); `nice -n 10 sage -python tailsub.py > tailsub.log 2>&1` (37 s for the five levels after the table; 66 s the first time with the table build, 8 workers).
The script was run three times; the last run is `tailsub.log`/`results.json`. Repairs: run 1: the window check had a convolution bug (reported "first mismatch n = 1", although R_py -> L_* to 1e-11 had already shown the window); fixed (S(n) = 6 b_*(n) for 1 <= n <= N in all five). Run 2: error table now excludes s = 1; omega = 0.5 zero count set to "none" (pole on the contour). Run 3: at the grid points s = 2 and s = 3 (y = 0), where Gamma(2-s) has a pole, L_*(2-s) was taken from the table at the exact point instead of at the nudged point s + 1e-6 i; fixed (it changed nothing in the table above except the s = 2 floor). The proposal's claims about the box, the readings and the expectations were not altered after the run.
Versions: Python 3.14.3 (Sage 10.9), numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1. Machine: Apple M-series, 15 cores, shared (load 4-6). Total compute about 4 min.
Rows: 10007 and 100019 rebuilt here (gitignored `rows_*.npz`; sha256 equal to those recorded in the front_law receipt), 5003/20021/50021 read from new-physics `brandt_rows` (not copied).
```
dea42715cdc2aefb1d5d356c7a96054f15d5370118baf93cb71af4a44be2cc80  rows_100019.npz
e477878f25d636156de929cf2cdb904aa8a66ed882edd9b9285a760a2ea6c91f  rows_10007.npz
e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532  new-physics rows_5003.npz
d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad  new-physics rows_20021.npz
6ee88cc2cacf2fc2893118e34a0b02c799c8b5ea83839d0cdae7f1bf84b01e74  new-physics rows_50021.npz
0f98d98f2cd5ee028eeda70d2ba66776df75aa822df50234b7b54fe117d6bdde  lcache.npz  (zeta*L(chi_-3) table, gitignored)
```
In git (sha256, at writing): proposal.md 496b3c8d97905e24011197f2ede7ede53ee7c6b1e1828eaeb9f802165e0eaf0d (last written before any run), tailsub.py 4041e5ea252bb462e50e1cf4fd9d7cfdb6b05727fd984ed9e50b0a74740004e8, results.json b44a250a05a322cc0d1fc1b27eafc6abfab7980a6704b5d4bc6f4558d60834ef, tailsub.log e09a04f72e2c137ada3266b8e5f79e41d5bc17666f3cda46c4d4d52165f99e22, build_10007.log eedc6068b85c46307eaeff64a4a215d23ba3da72c60eba4e3316f13c6462216a, build_100019.log 0bc1cdd15571732deb65f30fda1e6663579662374366a583b94c5f66b5495ca0.
Not done: no interior/boundary argument beyond the 0.01 grid and Nelder-Mead refinement; no evaluation at the Lean's own levels (none exists here); no p beyond 100019.
