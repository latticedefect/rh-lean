# Brandt row family at D = −108: the §7.5 step-1 test (2026-10-24)

Scripts in this directory (see `README.md`); levels p = 5003, 20021, 50021 (all ≡ 2 mod 3). Window N = p // 108 =
46, 185, 463. Every number below names its script and log. Inner product: Eichler, ⟨f, g⟩ = f* diag(u) g in the
coordinates where M(n) = diag(u)·T(n) (M(n)_{ab} = theta coefficient of I_a Ī_b, T(n) the Brandt operator); photon
v = (1/u_b), ⟨v, v⟩ = Σ 1/u_b. Rows: P_r = Σ_k ω^{rk} e_{x_k} on the three CM cells (r = 0 trivial, 1 = η, 2 = η̄).

**Caveats, stated once and binding on every table.** Finite windows (x ≤ N ≤ 463; n ≤ NMAX ≤ 214419). Every
height probed (|Im s| ≤ 30, T ≤ 10) is one where RH/GRH for L(η, s) and ζ_{ℚ(ω)} is already verified numerically;
nothing here is information about high zeros. Exponents are least-squares slopes over windows spanning a factor
7.7 to 230 in x and have not converged.

## Step 0. The level data (`rows_data.sage p 12`, logs `data_<p>.log`)

| p | H | CM cells (class indices) | units at the cells | Σ 1/u_b vs (p−1)/24 |
|---|---|---|---|---|
| 5003 | 418 | 199, 402, 404 | 2, 2, 2 | 2501/12 = 2501/12, exact |
| 20021 | 1669 | 25, 32, 1209 | 2, 2, 2 | 5005/6 = 5005/6, exact |
| 50021 | 4169 | 927, 928, 1609 | 2, 2, 2 | 12505/6 = 12505/6, exact |

The cell set is exactly three distinct classes at all three levels (one optimal embedding pair per cell), so the
row family is the three characters of Pic(O_6) ≅ ℤ/3, nothing larger. The cells at 5003 agree with afe_test.sage.

## Step 1. The row family: exact identities (`rows_identities.sage p`, logs `identities_<p>.log`)

All pairings computed exactly in ℤ[ω] for every n ≤ NMAX.

| identity | p = 5003 | p = 20021 | p = 50021 |
|---|---|---|---|
| G_η(n) = 6 a_η(n), a_η from ζ_{ℚ(∛2)}/ζ, **every** n (not only primes) | exact for 1 ≤ n ≤ 46; first failure n = 47 | exact for n ≤ 185; first failure 186 | exact for n ≤ 463; first failure 464 |
| G_η̄(n) = G_η(n) (both real integers) | all n ≤ 7560 | all n ≤ 34275 | all n ≤ 214419 |
| G_1(n) = 3 Σ_Q r_Q(n), Q over the 3 reduced forms of disc −108 (x²+27y², 4x²±2xy+7y²) | exact for n ≤ 46; first failure 47 | exact for n ≤ 185; first failure 186 | exact for n ≤ 463; first failure 464 |
| G_1(n) = 6 Σ_{d∣n} χ₋₃(d) (ζ_{ℚ(ω)} = L(η₀)) | fails first at n = 3 (then 4, 9, 12, 16, …) | same | same |
| cross pairings ⟨P_r, M(n) P_s⟩ = 0, r ≠ s (all six ordered pairs) | n ≤ 46; first nonzero 47 | n ≤ 185; first nonzero 186 | n ≤ 463; first nonzero 464 |

**What the trivial row is.** On the window G_1/6 is the class-sum theta of disc −108, not ζ_{ℚ(ω)}. The exact
Dirichlet quotient (G_1/6)/ζ_{ℚ(ω)} over n ≤ N has nonzero terms only at n = 1, 3, 4, 9, 12, 36 with values
1, −1, 2, 3, −2, 6 at all three levels, i.e. on the window

  Σ G_1(n)/6 · n^{−s} = ζ_{ℚ(ω)}(s) · (1 + 2·4^{−s}) · (1 − 3^{−s} + 3·9^{−s}).

Both correction factors have all their zeros on Re s = ½ (|4^{−s}| = ½, |3^{−s}| = 3^{−1/2}). Every identity in
the table fails first at the first integer ≥ p/108 (47, 186, 464).

**Independent checks** (column data: M(n)_{ab} for a in the cells, b over all H classes, n ≤ 60):
* photon: Σ_b M(n)_{ab}/u_b = σ₁(n) for each cell a and 1 ≤ n ≤ 60, exact in ℚ, all three levels;
* Hecke relation ⟨T(m)P_r, T(n)P_s⟩ = Σ_{d∣(m,n)} d ⟨P_r, T(mn/d²) P_s⟩ for all r, s and m, n ≤ 30:
  max |dev| = 1.06e−13, 9.6e−14, 1.01e−13 (float64 sums of integers up to ~1e5; relative ~1e−18).

## Step 2. Photon/cusp split and Deligne (`rows_identities.sage`, `rows_post.py`; logs `identities_<p>.log`, `post.log`)

⟨P, T(n)P⟩ = σ'(n)|⟨v, P⟩|²/⟨v, v⟩ + ⟨P^c, T(n)P^c⟩ with |⟨v, P_r⟩|² = |Σ_a P_a|² = 9 (r = 0), 0 (r = 1, 2),
σ'(n) = σ₁ of the p-free part of n. The split is algebraic once the photon check above holds; the cusp part's
theta constant term is 0 exactly (G_1(0) = 9 = photon constant term).

| p | photon weight of row 0 = 216/(p−1) | cusp mass row 0 | cusp mass rows η, η̄ |
|---|---|---|---|
| 5003 | 0.04318272691 | 5.95681727309 | 6 (photon weight exactly 0) |
| 20021 | 0.01078921079 | 5.98921078921 | 6 |
| 50021 | 0.004318272691 | 5.99568172731 | 6 |

Deligne check ρ_r(n) = |⟨P_r^c, T(n)P_r^c⟩| / (d(n)√n ⟨P_r^c, P_r^c⟩), all 2 ≤ n ≤ NMAX (n = 1 gives 1):

| p | row | max ρ, all n (at n) | max ρ, N < n ≤ NMAX (at n) | median ρ, n > N | 95th pct, n > N | violations |
|---|---|---|---|---|---|---|
| 5003 | 0 | 0.4952 (4) | 0.2282 (6914) | 0.0169 | 0.0701 | 0 |
| 5003 | η | 0.1890 (7) | 0.1183 (127) | 0.0051 | 0.0302 | 0 |
| 20021 | 0 | 0.4988 (4) | 0.1542 (25838) | 0.0081 | 0.0355 | 0 |
| 20021 | η | 0.1890 (7) | 0.0771 (229) | 0.0022 | 0.0142 | 0 |
| 50021 | 0 | 0.4995 (4) | 0.1109 (169553) | 0.0052 | 0.0235 | 0 |
| 50021 | η | 0.1890 (7) | 0.0613 (739) | 0.0013 | 0.0089 | 0 |

The all-n maxima sit on the window (fixed numbers: 6a_η(7) = −6 gives 6/(2·√7·6) = 0.1890). Off the window the
median ρ falls with p (η: 0.0051 → 0.0022 → 0.0013, about p^{−0.6}). The Fricke-dual coefficients
D_η(n) = ⟨P_η, T(n) W P_η⟩ behave the same way: max |D(n)|/(6 d(n)√n) = 0.185, 0.114, 0.089; median over n > N
0.0068, 0.0032, 0.0019 (`post.log`).

## Step 3a. The forward Fricke split per row (`rows_afe.sage p 12`, mpmath dps 30; logs `afe_<p>.log`)

Λ_r(s; A) = Ssum − ε_r Dsum with S_r(n) = ⟨P_r^c, T(n)P_r^c⟩, D_r(n) = ⟨P_r^c, T(n) W P_r^c⟩, W the Frobenius
permutation of the cells. The fixed cell and the sign are fixed by A-independence at s ∈ {0.8+3i, 1.3+7i},
A ∈ {1, 1.3}: **ε = −1 for all three rows at all three levels**; the fixed cell is the same for η and η̄ (cell 0 at
5003, as in afe_test.sage; cell 2 at 20021 and 50021). A-independence: 3.0e−16, 5.1e−16, 3.6e−16 (rows η, η̄);
2.9e−14, 3.8e−14, 6.5e−15 (row 0, cusp part, which is W-invariant so D_0 = S_0 and has no window vanishing).
D_η(n) = D_η̄(n) = 0 exactly for n < N.

The inverse (Möbius-inverted) data has **no** Fricke split: the Dirichlet inverse of a row sequence satisfies no
functional equation, so "the D-side of the inverted data" does not exist as an object. Step 3 therefore separates the
two sides for the forward rows only (3a) and measures the inverted data through the smoothed sums (3b).

Sweep A = √p/x (Ssum of length ~ x, Dsum of length ~ p/x). "Deligne(n ≥ N)" = Σ_{n≥N} d(n)√n·cm·|w_n|, the trivial
bound on Dsum using the window vanishing; "Deligne(all n)" the same over all n ≥ 1.

### 3a. Forward Fricke split, A = sqrt(p)/x, x in [6, N] (12 points); row 1 (= row 2)

| p | s | A-indep. (max rel. over x) | exp. of \|Ssum\| | exp. of \|Dsum\| | \|Dsum\| at x=6 | \|Dsum\| at x=N | \|Dsum\|/Deligne(n>=N) at x=6 / at x=N | \|Dsum\|/Deligne(all n) at x=6 / at x=N |
|---|---|---|---|---|---|---|---|---|
| 5003 | 0.55+0.0i | 0.0e+00 | +0.58 | -1.43 | 15.1 | 0.742 | 0.00997 / 0.0143 | 0.00392 / 0.000459 |
| 5003 | 0.55+3.0i | 1.6e-15 | -0.79 | -0.75 | 3.04 | 0.608 | 0.00591 / 0.0142 | 0.00445 / 0.00167 |
| 5003 | 0.55+6.5i | 1.1e-13 | -0.59 | -0.59 | 1.29 | 0.358 | 0.00647 / 0.014 | 0.00592 / 0.00274 |
| 5003 | 0.55+10.0i | 1.1e-11 | -0.58 | -0.58 | 0.825 | 0.232 | 0.00647 / 0.014 | 0.00592 / 0.00277 |
| 5003 | 1.00+0.0i | 1.3e-16 | +0.39 | -1.75 | 31.3 | 0.806 | 0.00945 / 0.0143 | 0.00543 / 0.000694 |
| 5003 | 1.00+3.0i | 4.7e-16 | -1.28 | -1.25 | 9.5 | 0.675 | 0.00671 / 0.0142 | 0.00614 / 0.00184 |
| 5003 | 1.00+6.5i | 1.7e-14 | -1.06 | -1.05 | 3.91 | 0.42 | 0.00654 / 0.014 | 0.00598 / 0.00267 |
| 5003 | 1.00+10.0i | 6.7e-12 | -1.04 | -1.04 | 2.51 | 0.278 | 0.0065 / 0.014 | 0.00594 / 0.00275 |
| 20021 | 0.55+0.0i | 1.1e-16 | +0.32 | -3.09 | 22.1 | 0.000173 | 0.00405 / 0.00636 | 0.00134 / 3.93e-08 |
| 20021 | 0.55+3.0i | 1.2e-15 | -0.94 | -2.66 | 4.46 | 0.000169 | 0.00242 / 0.00636 | 0.00169 / 1.69e-07 |
| 20021 | 0.55+6.5i | 1.1e-13 | -1.94 | -2.38 | 1.88 | 0.000154 | 0.00266 / 0.00636 | 0.00241 / 4.33e-07 |
| 20021 | 0.55+10.0i | 1.8e-11 | -2.29 | -2.29 | 1.21 | 0.000135 | 0.00266 / 0.00636 | 0.00241 / 5.91e-07 |
| 20021 | 1.00+0.0i | 1.3e-16 | +0.21 | -3.44 | 62.7 | 0.000148 | 0.00385 / 0.00636 | 0.00206 / 6.39e-08 |
| 20021 | 1.00+3.0i | 3.2e-16 | -0.54 | -3.11 | 19 | 0.000144 | 0.00275 / 0.00636 | 0.00248 / 1.98e-07 |
| 20021 | 1.00+6.5i | 4.0e-14 | -2.18 | -2.84 | 7.83 | 0.000133 | 0.00268 / 0.00636 | 0.00243 / 4.23e-07 |
| 20021 | 1.00+10.0i | 3.3e-12 | -2.68 | -2.75 | 5.01 | 0.000117 | 0.00267 / 0.00636 | 0.00242 / 5.78e-07 |
| 50021 | 0.55+0.0i | 1.8e-16 | +0.23 | -5.56 | 28.5 | 1.31e-11 | 0.00228 / 0.00377 | 0.000681 / 1.53e-15 |
| 50021 | 0.55+3.0i | 1.7e-15 | -0.76 | -5.23 | 5.73 | 1.3e-11 | 0.00137 / 0.00377 | 0.000908 / 6.74e-15 |
| 50021 | 0.55+6.5i | 1.8e-13 | -1.87 | -4.97 | 2.42 | 1.28e-11 | 0.00151 / 0.00377 | 0.00136 / 1.85e-14 |
| 50021 | 0.55+10.0i | 1.0e-11 | -3.10 | -4.86 | 1.55 | 1.24e-11 | 0.00151 / 0.00377 | 0.00136 / 2.79e-14 |
| 50021 | 1.00+0.0i | 1.6e-16 | +0.15 | -5.92 | 99.1 | 9.28e-12 | 0.00217 / 0.00377 | 0.00112 / 2.54e-15 |
| 50021 | 1.00+3.0i | 5.3e-16 | -0.36 | -5.67 | 30 | 9.23e-12 | 0.00155 / 0.00377 | 0.00139 / 8.02e-15 |
| 50021 | 1.00+6.5i | 3.7e-14 | -1.69 | -5.43 | 12.4 | 9.06e-12 | 0.00152 / 0.00377 | 0.00137 / 1.83e-14 |
| 50021 | 1.00+10.0i | 2.4e-12 | -2.93 | -5.32 | 7.92 | 8.79e-12 | 0.00151 / 0.00377 | 0.00136 / 2.76e-14 |

### 3a'. Same, row 0 (trivial, cusp part; self-dual, D_0 = S_0, no window vanishing)

| p | s | A-indep. | exp. of \|Ssum\| | exp. of \|Dsum\| | \|Dsum\| at x=6 | \|Dsum\| at x=N | max \|Dsum\|/Deligne(all n) |
|---|---|---|---|---|---|---|---|
| 5003 | 0.55+0.0i | 1.7e-16 | +1.01 | -0.07 | 327 | 284 | 0.177 |
| 5003 | 0.55+3.0i | 1.4e-16 | +0.66 | -0.59 | 11.7 | 7.49 | 0.0367 |
| 5003 | 0.55+6.5i | 7.6e-15 | +0.70 | +0.70 | 1.45 | 5.67 | 0.0438 |
| 5003 | 0.55+10.0i | 3.3e-13 | +0.69 | +0.69 | 0.909 | 3.68 | 0.0443 |
| 5003 | 1.00+0.0i | 0.0e+00 | +0.70 | -0.22 | 218 | 140 | 0.122 |
| 5003 | 1.00+3.0i | 6.8e-16 | +0.21 | +0.10 | 7.88 | 13 | 0.0358 |
| 5003 | 1.00+6.5i | 7.0e-14 | +0.25 | +0.25 | 4.25 | 6.88 | 0.0441 |
| 5003 | 1.00+10.0i | 5.7e-12 | +0.24 | +0.24 | 2.77 | 4.47 | 0.0445 |
| 20021 | 0.55+0.0i | 0.0e+00 | +0.87 | -0.06 | 994 | 807 | 0.183 |
| 20021 | 0.55+3.0i | 1.0e-16 | +0.61 | -0.11 | 38.9 | 22.1 | 0.0394 |
| 20021 | 0.55+6.5i | 5.4e-15 | +0.63 | +0.63 | 2.01 | 18.1 | 0.051 |
| 20021 | 0.55+10.0i | 2.2e-13 | +0.63 | +0.63 | 1.35 | 11.8 | 0.0516 |
| 20021 | 1.00+0.0i | 1.7e-16 | +0.56 | -0.20 | 603 | 298 | 0.129 |
| 20021 | 1.00+3.0i | 8.3e-15 | +0.13 | +0.12 | 23.7 | 31.1 | 0.0428 |
| 20021 | 1.00+6.5i | 1.5e-13 | +0.18 | +0.18 | 8.65 | 16.1 | 0.0514 |
| 20021 | 1.00+10.0i | 2.6e-12 | +0.18 | +0.18 | 5.61 | 10.4 | 0.0517 |
| 50021 | 0.55+0.0i | 1.1e-16 | +0.81 | -0.05 | 2.01e+03 | 1.58e+03 | 0.185 |
| 50021 | 0.55+3.0i | 5.1e-17 | +0.59 | -0.04 | 63.7 | 43.9 | 0.0404 |
| 50021 | 0.55+6.5i | 6.6e-15 | +0.59 | +0.59 | 2.7 | 36.6 | 0.053 |
| 50021 | 0.55+10.0i | 4.1e-13 | +0.59 | +0.59 | 1.74 | 23.7 | 0.0536 |
| 50021 | 1.00+0.0i | 0.0e+00 | +0.49 | -0.20 | 1.13e+03 | 476 | 0.131 |
| 50021 | 1.00+3.0i | 6.5e-16 | +0.14 | +0.14 | 20.5 | 51.1 | 0.0444 |
| 50021 | 1.00+6.5i | 1.2e-13 | +0.14 | +0.14 | 13.7 | 26.4 | 0.0533 |
| 50021 | 1.00+10.0i | 4.8e-11 | +0.14 | +0.14 | 8.9 | 17.1 | 0.0537 |

### 3a''. A = 1 (both sums of length ~ sqrt p): t = 0

| p | row | Re s | \|Ssum\| | \|Dsum\| | length (terms to 1e-16) |
|---|---|---|---|---|---|
| 5003 | 0 | 0.55 | 67.21 | 266.4 | 439 |
| 5003 | 0 | 1.00 | 121.2 | 121.2 | 439 |
| 5003 | 1 | 0.55 | 21.09 | 0.1442 | 439 |
| 5003 | 1 | 1.00 | 54.89 | 0.1331 | 439 |
| 20021 | 0 | 0.55 | 166.3 | 836.9 | 881 |
| 20021 | 0 | 1.00 | 325.9 | 325.9 | 881 |
| 20021 | 1 | 0.55 | 31.09 | 0.002489 | 881 |
| 20021 | 1 | 1.00 | 110.1 | 0.002377 | 881 |
| 50021 | 0 | 0.55 | 291 | 1730 | 1399 |
| 50021 | 0 | 1.00 | 603.2 | 603.2 | 1399 |
| 50021 | 1 | 0.55 | 40 | 2.133e-05 | 1399 |
| 50021 | 1 | 1.00 | 174 | 2.068e-05 | 1399 |

Effective lengths at A = 1, t = 0 (last term above 1e−16): 439, 881, 1399 = 6.2√p. At A = 1 the η-row dual side
is |Dsum| ≈ 8–10 × e^{−2πN/√p} (0.13, 0.0024, 2.1e−5 at s = 1 against e^{−2πN/√p} = 0.017, 2.7e−4, 2.2e−6).
For t ≳ 8 at A = 1 both sides are each much larger than Λ and cancel to the e^{−πt/2} size of Λ (the usual AFE
behaviour), so |Dsum|/|Ssum| → 1 there (`afe_<p>.json`, key `A1`).

## Step 3b. Möbius-inverted rows: smoothed sums (`rows_inverse.py p`, logs `inverse_<p>.log`)

μ_r = Dirichlet inverse of G_r(n)/G_r(1), n ≤ NMAX (as tighten.sage; the kernel needs n ≫ N). Row "0c" is the
trivial row with the photon removed; row "L" is the limit object, μ_L = coefficients of 1/L(η, s) (OpenAI's signal
with c = 0). μ_η = μ_L exactly for n ≤ N (first difference at N+1). Off the window the level's μ grows:
largest dyadic-block maximum of |μ_η| 17, 21.7, 42.3 against 4, 4, 8 for 1/L(η); of |μ_0| 199, 253, 601.

The level row η reproduces OpenAI's c = 0 signal for L(η): max_x |s_η − s_L|/|s_L| = 4.8e−4 / 3.9e−3 / 0.24 / 0.49
(T = 0, 3, 6.5, 10) at 5003; 1.2e−4 / 3.7e−5 / 2.2e−4 / 8.9e−3 at 20021; ≤ 2.8e−5 at 50021. The η exponents at T = 0
(0.284, 0.198, 0.158) are tighten.sage's (0.28, 0.20, 0.16).


| p | row | T | exponent | R_0 | R_0.1 | R_0.2 | \|s\|/sum\|mu K\|: max over x / at x=N | rel. share from n > N |
|---|---|---|---|---|---|---|---|---|
| 5003 | 0 | 0 | +1.592 | 7.2862 | 10.6851 | 15.6695 | 0.505 / 0.505 | 0.97 |
| 5003 | 0c | 0 | +0.593 | 0.6815 | 0.9994 | 1.4656 | 0.154 / 0.058 | 29.50 |
| 5003 | 1 | 0 | +0.284 | 0.3956 | 0.4549 | 0.5455 | 0.908 / 0.070 | 0.77 |
| 5003 | L | 0 | +0.284 | 0.3956 | 0.4549 | 0.5455 | 0.927 / 0.168 | 0.77 |
| 5003 | 0 | 3 | +0.884 | 1.1635 | 1.7062 | 2.5021 | 0.352 / 0.081 | 0.58 |
| 5003 | 0c | 3 | +0.868 | 1.0568 | 1.5498 | 2.2727 | 0.341 / 0.089 | 0.49 |
| 5003 | 1 | 3 | +0.497 | 0.3843 | 0.5636 | 0.8266 | 0.870 / 0.134 | 0.40 |
| 5003 | L | 3 | +0.497 | 0.3839 | 0.5630 | 0.8256 | 0.888 / 0.321 | 0.40 |
| 5003 | 0 | 6.5 | +0.782 | 1.4541 | 2.1324 | 3.1272 | 0.583 / 0.101 | 0.39 |
| 5003 | 0c | 6.5 | +0.786 | 1.4831 | 2.1750 | 3.1896 | 0.569 / 0.126 | 0.34 |
| 5003 | 1 | 6.5 | +0.097 | 0.3755 | 0.4254 | 0.4996 | 0.875 / 0.031 | 1.58 |
| 5003 | L | 6.5 | +0.157 | 0.3760 | 0.4266 | 0.5024 | 0.894 / 0.097 | 1.07 |
| 5003 | 0 | 10 | +0.173 | 0.4512 | 0.5558 | 0.6966 | 0.330 / 0.010 | 5.91 |
| 5003 | 0c | 10 | +0.188 | 0.4654 | 0.5752 | 0.7223 | 0.327 / 0.013 | 5.92 |
| 5003 | 1 | 10 | +0.320 | 0.3777 | 0.4292 | 0.5081 | 0.878 / 0.080 | 0.65 |
| 5003 | L | 10 | +0.217 | 0.3755 | 0.4246 | 0.4970 | 0.895 / 0.132 | 0.51 |
| 20021 | 0 | 0 | +1.340 | 14.4889 | 24.4204 | 41.1595 | 0.481 / 0.481 | 1.08 |
| 20021 | 0c | 0 | +0.892 | 1.4899 | 2.5112 | 4.2325 | 0.202 / 0.059 | 0.18 |
| 20021 | 1 | 0 | +0.198 | 0.3955 | 0.4549 | 0.5455 | 0.926 / 0.019 | 0.35 |
| 20021 | L | 0 | +0.198 | 0.3955 | 0.4549 | 0.5455 | 0.927 / 0.048 | 0.35 |
| 20021 | 0 | 3 | +0.580 | 1.1624 | 1.9592 | 3.3021 | 0.366 / 0.039 | 1.51 |
| 20021 | 0c | 3 | +0.560 | 0.9962 | 1.6791 | 2.8301 | 0.361 / 0.039 | 1.27 |
| 20021 | 1 | 3 | +0.516 | 0.3928 | 0.6263 | 1.0540 | 0.887 / 0.067 | 0.33 |
| 20021 | L | 3 | +0.516 | 0.3928 | 0.6263 | 1.0541 | 0.888 / 0.166 | 0.33 |
| 20021 | 0 | 6.5 | +0.676 | 1.5701 | 2.6464 | 4.4604 | 0.593 / 0.052 | 0.50 |
| 20021 | 0c | 6.5 | +0.680 | 1.6376 | 2.7601 | 4.6521 | 0.587 / 0.065 | 0.62 |
| 20021 | 1 | 6.5 | +0.204 | 0.3757 | 0.4265 | 0.6130 | 0.893 / 0.039 | 0.57 |
| 20021 | L | 6.5 | +0.204 | 0.3757 | 0.4265 | 0.6129 | 0.894 / 0.096 | 0.57 |
| 20021 | 0 | 10 | +0.523 | 0.5475 | 0.9228 | 1.5553 | 0.332 / 0.018 | 1.02 |
| 20021 | 0c | 10 | +0.533 | 0.5856 | 0.9870 | 1.6635 | 0.330 / 0.023 | 0.90 |
| 20021 | 1 | 10 | +0.150 | 0.3754 | 0.4244 | 0.4970 | 0.894 / 0.021 | 1.19 |
| 20021 | L | 10 | +0.149 | 0.3754 | 0.4244 | 0.4970 | 0.895 / 0.051 | 1.19 |
| 50021 | 0 | 0 | +1.237 | 23.9595 | 44.2624 | 81.7698 | 0.493 / 0.493 | 1.46 |
| 50021 | 0c | 0 | +0.899 | 1.7103 | 3.1596 | 5.8370 | 0.219 / 0.042 | 1.47 |
| 50021 | 1 | 0 | +0.158 | 0.3955 | 0.4549 | 0.5454 | 0.927 / 0.008 | 1.27 |
| 50021 | L | 0 | +0.158 | 0.3955 | 0.4549 | 0.5454 | 0.927 / 0.020 | 1.27 |
| 50021 | 0 | 3 | +0.809 | 2.2358 | 4.1304 | 7.6304 | 0.365 / 0.046 | 0.86 |
| 50021 | 0c | 3 | +0.810 | 2.2824 | 4.2165 | 7.7896 | 0.363 / 0.056 | 0.78 |
| 50021 | 1 | 3 | +0.502 | 0.3927 | 0.6341 | 1.1715 | 0.888 / 0.040 | 0.39 |
| 50021 | L | 3 | +0.502 | 0.3927 | 0.6341 | 1.1715 | 0.888 / 0.101 | 0.39 |
| 50021 | 0 | 6.5 | +0.661 | 1.8395 | 3.3983 | 6.2779 | 0.593 / 0.038 | 0.62 |
| 50021 | 0c | 6.5 | +0.662 | 1.8581 | 3.4326 | 6.3413 | 0.591 / 0.045 | 0.72 |
| 50021 | 1 | 6.5 | +0.367 | 0.3760 | 0.5924 | 1.0944 | 0.894 / 0.037 | 0.45 |
| 50021 | L | 6.5 | +0.367 | 0.3760 | 0.5924 | 1.0944 | 0.894 / 0.095 | 0.45 |
| 50021 | 0 | 10 | +0.486 | 1.1000 | 2.0322 | 3.7542 | 0.333 / 0.023 | 2.68 |
| 50021 | 0c | 10 | +0.483 | 1.0823 | 1.9994 | 3.6936 | 0.332 / 0.026 | 1.88 |
| 50021 | 1 | 10 | +0.273 | 0.3757 | 0.4282 | 0.7910 | 0.895 / 0.027 | 0.37 |
| 50021 | L | 10 | +0.273 | 0.3757 | 0.4282 | 0.7910 | 0.895 / 0.068 | 0.37 |


## Step 3c. Sum over the rows of |s_r|² against the large-sieve normalization (`rows_inverse.py`)

| p | family | T | exponent of sum_r \|s_r\|^2 | ratio to (p+N) sum_r sum_n \|mu_r K\|^2: max / median | ratio to (p+N) sum_r sum_{n<=N} \|mu_r\|^2: max |
|---|---|---|---|---|---|
| 5003 | rows {0,1,2} | 0 | +2.576 | 7.13e-03 / 4.00e-04 | 2.07e-03 |
| 5003 | rows {0,1,2} | 3 | +1.431 | 2.21e-04 / 1.58e-04 | 6.42e-05 |
| 5003 | rows {0,1,2} | 6.5 | +1.390 | 3.62e-04 / 3.47e-04 | 8.29e-05 |
| 5003 | rows {0,1,2} | 10 | +0.572 | 1.86e-04 / 1.10e-04 | 4.96e-06 |
| 5003 | rows {0c,1,2} | 0 | +0.866 | 1.46e-04 / 9.46e-05 | 2.15e-05 |
| 5003 | rows {0c,1,2} | 3 | +1.402 | 1.98e-04 / 1.59e-04 | 5.57e-05 |
| 5003 | rows {0c,1,2} | 6.5 | +1.399 | 3.73e-04 / 3.57e-04 | 8.74e-05 |
| 5003 | rows {0c,1,2} | 10 | +0.578 | 1.89e-04 / 1.16e-04 | 5.08e-06 |
| 20021 | rows {0,1,2} | 0 | +2.246 | 4.43e-03 / 4.46e-05 | 1.37e-03 |
| 20021 | rows {0,1,2} | 3 | +1.123 | 4.84e-05 / 2.53e-05 | 1.06e-05 |
| 20021 | rows {0,1,2} | 6.5 | +1.243 | 8.63e-05 / 7.50e-05 | 1.66e-05 |
| 20021 | rows {0,1,2} | 10 | +0.799 | 4.59e-05 / 1.32e-05 | 2.13e-06 |
| 20021 | rows {0c,1,2} | 0 | +1.329 | 4.83e-05 / 3.36e-05 | 1.46e-05 |
| 20021 | rows {0c,1,2} | 3 | +1.097 | 4.85e-05 / 2.50e-05 | 8.27e-06 |
| 20021 | rows {0c,1,2} | 6.5 | +1.251 | 8.67e-05 / 7.55e-05 | 1.81e-05 |
| 20021 | rows {0c,1,2} | 10 | +0.818 | 4.61e-05 / 1.35e-05 | 2.41e-06 |
| 50021 | rows {0,1,2} | 0 | +2.134 | 3.73e-03 / 1.58e-05 | 1.05e-03 |
| 50021 | rows {0,1,2} | 3 | +1.417 | 3.40e-05 / 1.23e-05 | 9.56e-06 |
| 50021 | rows {0,1,2} | 6.5 | +1.245 | 3.46e-05 / 2.86e-05 | 6.56e-06 |
| 50021 | rows {0,1,2} | 10 | +0.817 | 1.84e-05 / 5.51e-06 | 2.41e-06 |
| 50021 | rows {0c,1,2} | 0 | +1.414 | 2.05e-05 / 1.47e-05 | 5.35e-06 |
| 50021 | rows {0c,1,2} | 3 | +1.420 | 3.59e-05 / 1.23e-05 | 9.94e-06 |
| 50021 | rows {0c,1,2} | 6.5 | +1.246 | 3.46e-05 / 2.87e-05 | 6.67e-06 |
| 50021 | rows {0c,1,2} | 10 | +0.813 | 1.84e-05 / 5.50e-06 | 2.33e-06 |


With the photon in the trivial row (family {0, 1, 2}) the sum is dominated by row 0 (R_0 = 7.3, 14.5, 24.0 at T = 0,
growing with p; with the photon removed, 0.68, 1.49, 1.71). With three rows this is a statement about three sums,
not a family average: the ratios are ≤ 3.8e−4 (photon removed, sieve-normalized) at every (p, T), and the
(p + N) factor is what makes them small.

## Step 4. Sieve ratios (`rows_inverse.py`, `rows_post.py`; logs `inverse_<p>.log`, `post.log`)

c_r(n) = ⟨P_r^c, T(n)P_r^c⟩. R4a = Σ_r |Σ_{n<K} a_n c_r(n)|² / ((p+K) Σ|a_n|² Σ_r cm_r²) (the ratio as specified);
R4b = Σ_r ‖Σ_{n<K} a_n T(n) P_r^c‖² / ((p+K) Σ|a_n|² Σ_r cm_r), the spectral form Σ_r Σ_f w_{r,f} |Σ a_n λ_f(n)|²
with Gross weights w_{r,f} = |⟨P_r, f⟩|²/⟨f, f⟩, computed exactly from the Hecke relation (Gram matrix
⟨T(m)P^c, T(n)P^c⟩ = Σ_{d∣(m,n)} d c(mn/d²); needs c up to K²). The Gram matrices are positive semidefinite at every
(p, K) (smallest eigenvalue ≥ −2e−12, relative −5e−15). "sup_a R4b" is the exact supremum over all a (top
eigenvalue). The last two columns are step 5.

| p | K | vectors | R4a min / median / max | R4b min / median / max | sup_a R4b (exact) | actual/Deligne (linear 4a) min / med / max | actual/Deligne (squared 4b) min / med / max |
|---|---|---|---|---|---|---|---|
| 5003 | 11 | mu_0 n^-1/2 K(x/n) (12) | 2.3e-04 / 4.3e-04 / 7.9e-04 | 4.8e-04 / 9.2e-04 / 1.6e-03 | 3.52e-03 | 0.119 / 0.174 / 0.246 | 6.1e-02 / 7.8e-02 / 1.1e-01 |
| 5003 | 11 | mu_eta n^-1/2 K(x/n) (12) | 2.0e-04 / 2.0e-04 / 2.1e-04 | 2.1e-04 / 2.3e-04 / 3.2e-04 | 3.52e-03 | 0.385 / 0.553 / 0.709 | 2.6e-01 / 3.6e-01 / 5.3e-01 |
| 5003 | 11 | random unit (64) | 2.0e-05 / 1.2e-04 / 8.8e-04 | 9.4e-04 / 1.7e-03 / 2.6e-03 | 3.52e-03 | 0.015 / 0.035 / 0.109 | 1.9e-02 / 2.4e-02 / 4.6e-02 |
| 5003 | 23 | mu_0 n^-1/2 K(x/n) (12) | 2.8e-04 / 4.1e-04 / 8.9e-04 | 9.2e-04 / 1.6e-03 / 3.2e-03 | 1.08e-02 | 0.051 / 0.085 / 0.132 | 2.5e-02 / 3.2e-02 / 5.3e-02 |
| 5003 | 23 | mu_eta n^-1/2 K(x/n) (12) | 1.8e-04 / 2.1e-04 / 4.6e-04 | 2.4e-04 / 3.9e-04 / 1.0e-03 | 1.08e-02 | 0.116 / 0.226 / 0.397 | 8.0e-02 / 1.1e-01 / 2.1e-01 |
| 5003 | 23 | random unit (64) | 8.8e-06 / 1.2e-04 / 3.8e-04 | 2.3e-03 / 3.5e-03 / 5.5e-03 | 1.08e-02 | 0.004 / 0.013 / 0.027 | 5.8e-03 / 7.7e-03 / 9.7e-03 |
| 5003 | 46 | mu_0 n^-1/2 K(x/n) (12) | 6.5e-05 / 5.5e-04 / 1.5e-03 | 1.4e-03 / 3.4e-03 / 7.1e-03 | 3.17e-02 | 0.014 / 0.033 / 0.059 | 7.5e-03 / 1.0e-02 / 1.8e-02 |
| 5003 | 46 | mu_eta n^-1/2 K(x/n) (12) | 2.0e-04 / 2.8e-04 / 9.4e-04 | 4.4e-04 / 1.3e-03 / 3.8e-03 | 3.17e-02 | 0.042 / 0.095 / 0.166 | 3.4e-02 / 4.1e-02 / 5.8e-02 |
| 5003 | 46 | random unit (64) | 5.1e-05 / 1.8e-04 / 9.9e-04 | 5.1e-03 / 7.5e-03 / 1.0e-02 | 3.17e-02 | 0.003 / 0.007 / 0.015 | 2.0e-03 / 2.8e-03 / 3.9e-03 |
| 20021 | 46 | mu_0 n^-1/2 K(x/n) (12) | 1.5e-05 / 1.5e-04 / 4.0e-04 | 3.5e-04 / 8.7e-04 / 2.0e-03 | 7.56e-03 | 0.013 / 0.033 / 0.060 | 8.0e-03 / 1.0e-02 / 1.9e-02 |
| 20021 | 46 | mu_eta n^-1/2 K(x/n) (12) | 5.1e-05 / 7.3e-05 / 2.3e-04 | 1.1e-04 / 3.2e-04 / 8.9e-04 | 7.56e-03 | 0.043 / 0.096 / 0.167 | 3.4e-02 / 4.0e-02 / 5.8e-02 |
| 20021 | 46 | random unit (64) | 5.4e-06 / 6.6e-05 / 2.4e-04 | 1.4e-03 / 2.0e-03 / 2.6e-03 | 7.56e-03 | 0.002 / 0.008 / 0.013 | 2.3e-03 / 2.9e-03 / 3.5e-03 |
| 20021 | 92 | mu_0 n^-1/2 K(x/n) (12) | 2.1e-05 / 1.4e-04 / 5.1e-04 | 7.5e-04 / 1.7e-03 / 3.6e-03 | 2.02e-02 | 0.009 / 0.015 / 0.030 | 4.5e-03 / 5.1e-03 / 8.9e-03 |
| 20021 | 92 | mu_eta n^-1/2 K(x/n) (12) | 4.4e-05 / 8.4e-05 / 4.9e-04 | 3.3e-04 / 8.2e-04 / 1.7e-03 | 2.02e-02 | 0.019 / 0.056 / 0.092 | 1.8e-02 / 2.3e-02 / 3.0e-02 |
| 20021 | 92 | random unit (64) | 4.7e-06 / 4.2e-05 / 1.6e-04 | 3.0e-03 / 4.0e-03 / 5.5e-03 | 2.02e-02 | 0.001 / 0.003 / 0.005 | 8.9e-04 / 1.1e-03 / 1.2e-03 |
| 20021 | 185 | mu_0 n^-1/2 K(x/n) (12) | 7.6e-05 / 2.0e-04 / 8.2e-04 | 1.6e-03 / 3.5e-03 / 8.2e-03 | 4.97e-02 | 0.005 / 0.009 / 0.015 | 1.8e-03 / 2.0e-03 / 4.0e-03 |
| 20021 | 185 | mu_eta n^-1/2 K(x/n) (12) | 2.5e-05 / 1.0e-04 / 8.6e-04 | 8.5e-04 / 1.5e-03 / 3.2e-03 | 4.97e-02 | 0.009 / 0.024 / 0.077 | 8.2e-03 / 1.1e-02 / 1.8e-02 |
| 20021 | 185 | random unit (64) | 6.3e-06 / 5.3e-05 / 3.0e-04 | 6.7e-03 / 7.8e-03 / 1.0e-02 | 4.97e-02 | 0.001 / 0.001 / 0.003 | 3.7e-04 / 4.1e-04 / 4.8e-04 |
| 50021 | 115 | mu_0 n^-1/2 K(x/n) (12) | 1.7e-05 / 5.6e-05 / 2.6e-04 | 4.0e-04 / 8.9e-04 / 1.8e-03 | 1.13e-02 | 0.006 / 0.012 / 0.023 | 2.7e-03 / 3.4e-03 / 6.2e-03 |
| 50021 | 115 | mu_eta n^-1/2 K(x/n) (12) | 1.5e-05 / 3.7e-05 / 2.5e-04 | 1.9e-04 / 4.3e-04 / 8.6e-04 | 1.13e-02 | 0.012 / 0.044 / 0.091 | 1.5e-02 / 2.0e-02 / 2.7e-02 |
| 50021 | 115 | random unit (64) | 9.5e-07 / 2.2e-05 / 2.0e-04 | 1.6e-03 / 2.0e-03 / 2.6e-03 | 1.13e-02 | 0.001 / 0.002 / 0.006 | 7.1e-04 / 7.9e-04 / 9.6e-04 |
| 50021 | 231 | mu_0 n^-1/2 K(x/n) (12) | 3.5e-05 / 8.5e-05 / 2.9e-04 | 8.5e-04 / 1.7e-03 / 3.7e-03 | 2.86e-02 | 0.004 / 0.008 / 0.012 | 1.4e-03 / 1.7e-03 / 3.2e-03 |
| 50021 | 231 | mu_eta n^-1/2 K(x/n) (12) | 1.5e-05 / 4.5e-05 / 3.9e-04 | 4.4e-04 / 7.8e-04 / 1.6e-03 | 2.86e-02 | 0.009 / 0.020 / 0.068 | 6.5e-03 / 8.6e-03 / 1.4e-02 |
| 50021 | 231 | random unit (64) | 9.4e-07 / 2.4e-05 / 2.0e-04 | 3.5e-03 / 4.1e-03 / 5.0e-03 | 2.86e-02 | 0.000 / 0.001 / 0.003 | 2.8e-04 / 3.1e-04 / 3.6e-04 |
| 50021 | 463 | mu_0 n^-1/2 K(x/n) (12) | 2.0e-05 / 6.1e-05 / 1.7e-04 | 1.6e-03 / 3.4e-03 / 7.5e-03 | 7.77e-02 | 0.001 / 0.003 / 0.006 | 5.8e-04 / 6.8e-04 / 1.3e-03 |
| 50021 | 463 | mu_eta n^-1/2 K(x/n) (12) | 1.3e-05 / 4.9e-05 / 5.4e-04 | 7.6e-04 / 1.4e-03 / 3.0e-03 | 7.77e-02 | 0.005 / 0.010 / 0.045 | 3.3e-03 / 4.2e-03 / 7.2e-03 |
| 50021 | 463 | random unit (64) | 4.0e-06 / 2.3e-05 / 9.9e-05 | 7.3e-03 / 8.2e-03 / 9.2e-03 | 7.77e-02 | 0.000 / 0.000 / 0.001 | 1.1e-04 / 1.2e-04 / 1.4e-04 |

**The normalized sieve constant.** C(K) = sup_b Σ_r ‖Σ_{n<K} b_n n^{−1/2} T(n) P_r^c‖² / (Σ|b_n|² Σ_r cm_r), exact
(top eigenvalue), `post.log`:

| p | K | C(K), rows {0, η, η̄} | C_0 (trivial row) | C_η (= C_η̄) |
|---|---|---|---|---|
| 5003 | 11 | 2.523 | 5.679 | 1.417 |
| 5003 | 23 | 4.059 | 10.36 | 1.614 |
| 5003 | 46 | 6.219 | 16.91 | 2.161 |
| 20021 | 46 | 5.991 | 16.25 | 2.056 |
| 20021 | 92 | 8.483 | 23.86 | 2.270 |
| 20021 | 185 | 11.98 | 34.49 | 2.658 |
| 50021 | 115 | 9.959 | 28.29 | 2.322 |
| 50021 | 231 | 14.03 | 40.51 | 2.762 |
| 50021 | 463 | 20.05 | 58.57 | 3.238 |

Fit over all nine (p, K): C(K) ≈ 0.73 K^{0.54}. At fixed K = 46 it does not depend on p (6.22 vs 5.99). The growth
is carried by the trivial row (C_0/√K = 1.71, 2.49, 2.54, 2.72 at K = 11 (5003), 46 (5003), 185 (20021), 463 (50021)); the η row grows slowly
(1.42 → 3.24 over K = 11 → 463, about K^{0.22}). A harmonic-weight spectral large sieve would have C = O(1 + K/p);
with the Gross weights of these rows the constant is not O(1) in K.

## Step 5. Against the trivial Deligne bound

Columns "actual/Deligne" in the step-4 table: linear form Σ_r |Σ a_n c_r(n)| / ((Σ|a_n| d(n)√n) Σ_r cm_r), squared
form Σ_r ‖Σ a_n T(n)P_r^c‖² / ((Σ|a_n| d(n)√n)² Σ_r cm_r). For the μ_η-vectors the median linear ratio falls from
0.553 (p = 5003, K = 11) to 0.010 (p = 50021, K = 463); for random vectors the median is ≤ 0.035 everywhere and
4.8e−4 at (50021, 463). For the forward dual side (step 3a) the ratio to the window-aware Deligne bound at x = 6 is
0.0065, 0.0027, 0.0015 (T ≥ 3; at T = 0: 0.0099, 0.0040, 0.0023) at p = 5003, 20021, 50021: about p^{−0.64}.

## Reading

The forward Fricke-dual short sums of the nonprincipal rows grow slower than the trivial Deligne bound. At fixed
x = 6 (dual length ≈ p/6) |Dsum| is 0.0065, 0.0027, 0.0015 of the window-aware Deligne bound at p = 5003, 20021,
50021, which scales as p^{−0.64}; the per-coefficient source is visible directly (median |D(n)|/(6d(n)√n) off the
window 0.0068, 0.0032, 0.0019). Across the window |Dsum| *decreases* in x, with exponents −0.6 to −1.75 (5003),
−2.3 to −3.4 (20021), −4.9 to −5.9 (50021), down to 0.2–0.8, 1.2e−4–1.7e−4 and 0.9e−11–1.3e−11 at x = N: that is the exact window
vanishing D(n) = 0 for n ≤ N together with the incomplete-Γ cutoff, a structural effect and not cancellation. All
of this is forward data (coefficients of L(η) on the window, weight-2 level data off it). The Möbius-inverted rows
have no dual side, so the probe of §7.3 ("the dual-side short sum of the Möbius-inverted level data") has no object
at these levels. What the inverted rows give is the c = 0 signal of 1/L(η) itself (agreement 3e−5 at p = 50021),
with the window exponents of tighten.sage (η row: 0.10–0.52 over T ∈ {0, 3, 6.5, 10}, R_0 flat at 0.375–0.396,
R_{0.2} rising with p at T = 3 and 6.5). The row-family sieve holds in the (p + K) normalization with room
(exact sup ≤ 0.078 over all computed (p, K)), but the normalized constant grows like K^{0.54}, mostly from the
trivial row; the η row alone grows like K^{0.22}. No measurement here bounds an inverse short sum unconditionally;
the only smallness seen beyond Deligne is on the forward side.

## Exact results (1e−10 or better)
* G_η(n) = 6a_η(n) for **every** n ≤ N (not only primes), exactly, at p = 5003, 20021, 50021; first failure at
  n = ⌈p/108⌉. Earlier work (TWISTED_CM_RESULTS.md) had primes ℓ ≤ 150 only.
* G_1(n) = 3 Σ_{Q ∈ Cl(−108)} r_Q(n) exactly for n ≤ N; equivalently, on the window, the trivial row is
  ζ_{ℚ(ω)}(s)(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}), not ζ_{ℚ(ω)} = L(η₀) (differs at n = 3).
* Cross pairings vanish exactly for n ≤ N, first nonzero at ⌈p/108⌉, at all three levels.
* Photon eigenvector and Eichler mass exact; photon weight of the trivial row 216/(p−1), of η and η̄ exactly 0.
* Fricke split: ε = −1 for every row; A-independence 3.6e−16 to 3.8e−14 at the test points; ≤ 5e−11 over the
  A = √p/x sweeps (the larger values at T = 10, from cancellation at 30 digits).
* Hecke relation for the row vectors to 1.1e−13 absolute (m, n ≤ 30); Hecke Gram matrices PSD to 5e−15 relative.

## Not done / limits
* Step 3's "dual short sums of the Möbius-inverted data" are not computable: no functional equation exists for
  them (see 3a). Replaced by the smoothed sums (3b) and the forward dual sums (3a).
* The cusp-space sieve uses the three rows' Gross weights, not harmonic weights over the full eigenbasis; the full
  Brandt eigenbasis was not diagonalized (H = 418, 1669, 4169). The Hecke relation was checked directly from the
  column data only for m, n ≤ 30; for larger K the Gram matrix rests on the Hecke relation (a theorem).
