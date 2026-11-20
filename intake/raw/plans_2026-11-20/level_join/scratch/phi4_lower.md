# phi4_lower — the thesis's φ⁴ witness as a lower bound for ζ's Hecke-2 deficit (quick test, 2026-11-20)

Quick test, not a receipt; nothing here is on the record. Script `phi4_lower.py` (modes: none = T1–T4, `extra`, `t5` with
`P4_PP=12`), output `phi4_lower.out` (T1–T4, then T5 appended), `phi4_lower.extra.out`, `phi4_lower.json`.

**Reading taken from the Lean.** `cCoef g m = Λ(m) m^{-1/2} g(log m)` evaluates the window itself at `log m`; a window at
level x is supported in `|w| ≤ log(x)/2`, so only `m ≤ √x` enter `Z` (x = 17: m = 2, 3, 4). Main normalisation:
`T_m = B_p(m)/√m` symmetrised, so `e` is the photon eigenvalue of `Z` (the hypothesis of `QE_nonneg`) and `QE ≥ 0`.
Side line `_U`: `T_m = B_p(m)` (the 167 instance's `S₂`), `e` as written. `P` from the eigenvalues of `B_p(2)`.
`D_ζ` from `born_deficit.py`/`battery.py` (reproduces `battery.out`: 1.35e4 … 27.22); zero side with 813 zeros (γ ≤ 1200)
agrees with the prime side to every printed digit at x = 5, 7, 11, 17. Difference version: `8F(v) − F(T₂v)`.
Checks: Eichler's trace formula against Sage for `Tr B(m)B(n)`, 216 of 216; trace-formula QE against Brandt-module QE,
1e-16.

**Golden sector.** Empty (G ≡ 0) at all five battery levels; non-empty at 23 of 427 prime levels ≤ 3001 (dims 2–6:
23, 67, 107, 167, 191, …, 2039, …). Tested separately at 167, 1319, 2039.

## T1 one level, battery windows x = 2, 2.5, 3, 4, 5, 7, 11, 17

Ratio F/D_ζ per window (p = 2003; other levels within ±15 %):

| candidate | x = 2 … 4 | 5 | 7 | 11 | 17 | min / max over p = 101 … 2003 |
|---|---|---|---|---|---|---|
| ¾QE + 2G | 0 | 0.455 | 0.0112 | 0.799 | 0.0465 | max 0.876 → 0.799 |
| QE | 0 | 0.607 | 0.0149 | 1.07 | 0.062 | max 1.17 → 1.07 |
| G | 0 | 0 | 0 | 0 | 0 | (golden: 167 max 0.075, 2039 max 0.027) |
| Q5 | 0 | −0.0084 | −0.0002 | −0.0028 | −0.0005 | min −0.039 … −0.201, sign changes with p |
| φ⁴ | 0 | 0.447 | 0.011 | 0.796 | 0.046 | max 0.85 → 0.80 |
| QE_U / φ⁴_U | 0 | 1.22 / 0.91 | 0.03 / 0.022 | 3.19 / 2.42 | 0.13 / 0.10 | |

Difference versions (p = 2003): ¾QE+2G −0.011, −1.44, −0.018, −0.060, 3.02, −0.187, 6.30, −3.51; QE min −4.68, φ⁴ min −3.82,
QE_U min −34.6: **negative on six of eight windows at every level** (D_ζ > 0 there). Spread: ∞ for all (zeros at x ≤ 4).

## T2 generalized eigenvalues, (candidate, D_ζ) at level y

Basis `loc_space(y, N)`: N even pole-free windows, pairs of bumps of radius 0.9L/N at jL/N, L²-orthonormalised
(cond(R) ≈ 10, cond(D_ζ) ≤ 1.3e3; the first Chebyshev basis was ill-conditioned, cond 1e17, and was discarded).
c_min = 0 to rounding for QE, ¾QE+2G, φ⁴ (finite rank). c_max, p = 2003:

| y | candidate | N = 4 | 8 | 16 | 32 | diff version c_min at N = 4 / 32 |
|---|---|---|---|---|---|---|
| 5 | ¾QE+2G | 0.861 | 4.08 | 3.73 | 10.7 | −8.7 / −13.9 |
| 5 | QE | 1.15 | 5.44 | 4.98 | 14.2 | −11.6 / −18.6 |
| 5 | φ⁴ | 0.845 | 4.00 | 3.67 | 10.5 | −7.1 / −15.5 |
| 11 | ¾QE+2G | 3.58 | 10.1 | 6.34 | 22.5 | −24.6 / −52.9 |
| 17 | ¾QE+2G | 41.9 | 17.2 | 18.1 | 9.83 | −27.2 / −64.2 |
| 17 | φ⁴ | 41.7 | 17.1 | 17.6 | 10.9 | (φ⁴ c_min −0.034 at N = 32: Q5 makes it indefinite) |

Q5: c_min < 0 everywhere (−0.016 … −62.9). Levels 101, 503 within ±15 % of 2003. Not stable in N. Direct check
(`extra`): windows concentrating at log 2 (y = 17), QE/D_ζ = 1.21, 1.46, 1.90, 2.78 for radius r = 0.1, 0.05, 0.025,
0.0125 (log 3: 1.30, 1.14, 1.54, 2.25): **grows without a visible bound** (point values against a form of size
∫ĝ² log τ).

## T3 summed over prime levels 11 ≤ p ≤ X (trace formula to X = 10⁷; Brandt modules to 3001)

A = Σ w_p QE_p / Σ w_p (thesis normalisation, needs no subtraction; tends to the mass form, the (p−1)/24 terms).
B = Σ w_p [Tr_cusp Z² − mass] / Σ w_p (unnormalised, mass subtracted: the prime-sum part).

| form | x = 5 | 7 | 11 | 17 | diff-version min | c_max y=5 N=8/32 | y=11 | y=17 |
|---|---|---|---|---|---|---|---|---|
| QE A Riesz X=10⁷ | 0.573 | 0.0141 | 1.00 | 0.0587 | −4.41 | 5.14 / 13.4 | 12.6 / 28.4 | 21.7 / 12.4 |
| QE A equal X=10⁷ (= mass) | 0.610 | 0.015 | 1.06 | 0.061 | −4.62 | 5.47 / 14.3 | 13.7 / 29.6 | 22.7 / 13.1 |
| QE B Riesz X=10⁷ | −0.532 | −0.013 | −0.589 | −0.019 | | c_max ≈ 0, c_min −4.77 / −12.5 | −21.1 / −23.2 | −20.6 / −17.2 |
| ¾QE+2G A Riesz X=3001 | 0.409 | 0.010 | 0.793 | 0.046 | −3.27 | 3.67 / 9.59 | 8.76 / 23.1 | 17.6 / 9.69 |
| G B Riesz X=3001 | 0.059 | 0.0015 | 0.18 | 0.008 | −0.50 | 0.53 / 1.39 | 1.86 / 4.73 | 3.93 / 2.13 |

As X grows the summed forms converge (A: 0.39 → 0.573 at x = 5 from X = 100 to 10⁷) to a fixed form of the same shape
as one level: x ≤ 4 still 0, x = 7 still ≈ 0.014, spread ∞. **No flattening.** B is ≤ 0 on every tested window.

## T4 control

Planted quadruple ½ ± 0.4 + 11.5i (most negative of γ₀ ∈ [2, 60], δ ∈ {0.1, 0.25, 0.4}): on the N = 16, y = 17 window
v* D_ζ = 1, D′ = −98.8; on the battery window x = 17, D′ = −33.5 (D_ζ 27.2). There QE (2.23), ¾QE+2G (1.67), φ⁴ (3.13)
at p = 2003 are ≥ 0 > D′: the lower bound is violated, so the test can fail. The candidates do not move (they contain no
ζ zeros).

## Verdicts (tested space: battery windows and loc_space, y = 5, 11, 17, N ≤ 32, levels 101 … 2003, sums to 10⁷)

- ¾QE + 2G: **not decided as a lower bound, and no constant found**: ≥ 0 everywhere; c_max 0.86 … 42, not stable in N,
  and unbounded along windows concentrating at log 2. Identically 0 on windows x ≤ 4. Difference version: **not a lower
  bound** (negative, battery x = 2.5: −1.44 D_ζ).
- QE: as ¾QE+2G (c_max 1.15 … 56). Difference version not a lower bound (x = 17: −4.68 D_ζ).
- G: 0 at the battery levels; at golden levels ≥ 0, c_max 0.10 … 2.1, same instability; difference version negative.
- Q5: **not a lower bound** (negative at x = 5, p = 2003: −0.0084 D_ζ; c_min < 0 on every space).
- φ⁴: **not a lower bound** on the full space (c_min −0.034 at y = 17, N = 32, p = 2003; −0.447 at p = 101); on the battery
  windows ≥ 0, ratio ≤ 0.85. Difference version negative (x = 17: −3.82 D_ζ).
- Summed QE (A): converges to the mass form, c_max 5.1 … 28, no flattening; summed B: ≤ 0, not a lower bound.

## T5 the rung sweep, D_ζ^(D) = D_ζ + (rungTemp(D)² − 8)·W, rungTemp D = 2^(D/4) + 2^(1−D/4)

rungTemp²: 9 (D = 0, 4), 8.243 (1, 3), 8 (2), 8.06 (2.5), 8.55 (3.5), 12.5 (6), 20.25 (8). Grids nq = 3000, τ ≤ 1500
(c_max at D = 2 reproduces T2's nq = 9000, τ ≤ 3000 values).

(a) Battery windows, ¾QE+2G at p = 2003, F/D^(D):

| D | x = 5 | 7 | 11 | 17 | max (101 / summed QE) |
|---|---|---|---|---|---|
| 2 | 0.455 | 0.0112 | 0.799 | 0.0465 | 0.876 / 1.00 |
| 3 | 0.426 | 0.0105 | 0.755 | 0.0447 | 0.827 / 0.948 |
| 4 | 0.355 | 0.0088 | 0.643 | 0.040 | 0.705 / 0.808 |
| 8 | 0.102 | 0.0026 | 0.202 | 0.0156 | 0.221 / 0.253 |

x ≤ 4: 0 at every D. W on the battery windows: 2914 … 4.39 (> 0).

(b, c) c_max of (¾QE+2G at 2003, D^(D)) and of summed QE; least eigenvalue of W/∫v² on every space 0.0030 … 0.033 (> 0);
D^(D)/∫v² range e.g. y = 17, N = 16: [0.0171, 21.1] at D = 2.

| y, N | D = 2 | 3 | 4 | 6 | 8 | smallest D with c_max ≤ 1 (¾QE+2G; summed QE) |
|---|---|---|---|---|---|---|
| 5, 4 | 0.861 | 0.820 | 0.721 | 0.476 | 0.274 | 2; 3.32 |
| 5, 8 | 4.08 | 3.76 | 3.05 | 1.70 | 0.888 | 7.64; none ≤ 8 |
| 5, 16 | 3.73 | 3.49 | 2.94 | 1.77 | 0.965 | 7.90; none |
| 5, 32 | 10.7 | 8.35 | 6.05 | 3.11 | 1.55 | none |
| 11, 4 / 8 / 16 / 32 | 3.58 / 10.1 / 6.34 / 22.5 | 3.39 / 9.57 / 6.02 / 19.5 | 2.93 / 8.34 / 5.22 / 14.8 | | | none |
| 17, 4 / 8 / 16 / 32 | 41.9 / 17.2 / 18.1 / 9.83 | 39.9 / 15.4 / 16.2 / 9.16 | 34.9 / 12.1 / 12.4 / 7.71 | | 12.3 / 3.48 / 3.15 / 2.58 | none |

c_max at D = 3 and D = 4 is not stable in N (y = 5: 0.82, 3.76, 3.49, 8.35 at D = 3).

(d) Control at D = 3 (y = 17, N = 16, γ₀ ∈ [1, 60]): least generalized eigenvalue of (D^(3) + Δ, D^(3)) is −3.53, −18.2,
−27.6 for δ = 0.1, 0.2, 0.24 (inside the strip) and −33.1, −46.3, −93.4 for δ = 0.26, 0.3, 0.4 (outside): **both make
D^(3) negative**; nothing changes at δ = ¼ (D = 2: −3.75 … −102.6, the same picture).

(e) W > 0 on every space, and c_max(D) is non-increasing on [2, 8] in every case; c_max(D) = c_max(4 − D) to 1e-13. Beyond
4 rungTemp² keeps growing and c_max keeps falling: no repetition, no cycle in D.

(f) c_max(¾QE+2G at 2003, D_ζ) on loc_space(y, N) for 48 y from 4.2 to 40 (step 0.048 in log y): jagged, rising
(N = 8: 0.04 at 4.2, 8.9 at 9.05, 51.5 at 13.3, 153 at 40). Local maxima are 2–3 grid steps apart (0.096–0.19 in log y),
not log 2, 2 log 2 or log 3: no period resolved; the jumps follow where the fixed bump grid falls against the points
log m. The one-window alternation (0.46, 0.011, 0.80, 0.05) is a different effect: the qbump's value at log 2 (a(v) at
x = 5, 7: −17.7, 2.08).

(g) Modulated bumps, τ₀ = 0 … 40 (y = 17 and 40): below τ₀ ≈ 12 D_ζ is ≈ 1e-4 and the ratio is 60 … 6000; above, the
ratio's local maxima sit at τ₀ = 18, 23, 28, 32, 36 (both y), spacing 4–5 ≈ π/log 2 = 4.53, where 8 sin²(τ log 2) in D_ζ
vanishes (18.1, 22.7, 27.2, 31.7, 36.3). It cycles with half the period 2π/log 2, from the deficit's sin² factor.
