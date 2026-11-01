# parity_gap — RESULTS

VERDICT: MIXED — no refuting outcome anywhere, on either basis (2 × 186 runs: 31 x from 1.05 to 10, J = 20/30/40 per
sector, dps 100/150): the ground state is even and simple, even₀ < odd₀ < even₁ < odd₁, and A₀'s ground state is even,
simple and one-signed in every run. The registered convergence criterion (3 significant digits across J = 30 → 40 and
dps 100 → 150 on every tracked quantity, orderings at 10× the largest disagreement) is met at **no** x with the brief's
basis (1 − u²)² Pₙ(u), and at **x ≤ 2.01 only** (1.05, 1.5, 1.99, 2, 2.01) with the plain Legendre basis Pₙ(u) of
addendum P5. Precision and quadrature are never the issue (dps 100 = 150, N = 200 = 300, all 30 stored digits); basis
truncation is, and for x ≥ 6.99 neither basis decides even the orderings.

**Main run, brief's basis (1 − u²)² Pₙ(u)** (`data/parity_gap.jsonl`, `data/tables.md`). J = 30 → 40 changes even₀ by
0.04 % (x = 1.05), 3 % (3.5), 8 % (5), 24 % (6), ×11 (7), ×10⁴ (10).

## Per prediction
- **P1** (even, simple ground state; interlacing): holds in all 186 runs. Taking each ordering decision against the
  J = 30 → 40 change of its own two eigenvalues, every gap exceeds 10× that change for **x ≤ 5.01** (smallest ratio 11, at
  5.01); at x = 6 odd₀ − even₀ is only 5.4× the change; for x ≥ 6.99 the J-change exceeds the gaps (ordering undecided).
  The registered (stricter) reading — 3 digits on every quantity — decides nothing. P1: not refuted; not converged.
- **P2** (A₀ = form without pole): A₀'s ground state is even and simple by O(1) gaps (A₀ even₀ ≈ −1.3 … −5.1 against
  A₀ even₁, A₀ odd₀ ≥ 0) and one-signed (0 sign changes of `Σ cₙPₙ(u)` on 4001 points) at every x, J, dps. A₀ even₀ moves
  by rel. 2–10 × 10⁻⁴ from J = 30 to 40 (just short of the 5 × 10⁻⁴ criterion, met only at x = 1.05). Mechanism, read off
  the numbers: A₀ even₀ ≈ −2‖M‖²_{G⁻¹} (gain / 2‖M‖² between 0.919 and 0.994 on the grid: 0.965 at 1.05, 0.92 at 2, 0.963 at 3, 0.981 at 5, 0.994 at 10), i.e. on the even sector
  `A₀ = W − 2|M⟩⟨M|` with W ≥ 0 and nearly null on the low modes, so A₀'s ground state is essentially the Riesz vector of
  M, the positive function cosh(w/2) — Perron–Frobenius positivity holds, and for this reason.
- **P3** (margin vs rank-one shifts): margin = A₀ gap − gain − loss exactly. The gain cancels A₀'s parity gap to within
  the margin, and the odd loss removes 0.9989 (x = 3) … 0.99998 (x = 10) of A₀'s odd ground energy; margin / A₀ gap falls
  from 0.92 (x = 1.05) to 1.4 × 10⁻³⁵ (x = 10). odd₀/even₀ grows 1.70 → ≈ 2000 (non-monotone at 8.5, 9.5, where J is
  far from converged).

## Table (J = 40, dps 150; full 31-row tables in `data/tables.md`)

| x | even₀ | odd₀ | even₁ | odd₁ | odd₀/even₀ | A₀ even₀ | A₀ even₁ | A₀ odd₀ | gain | loss | A₀ g₀ sign ch. | rel ΔJ even₀ | ordering decided |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.05 | 1.615 | 2.743 | 3.242 | 3.583 | 1.70 | 1.521 | 3.24 | 2.743 | 0.0941 | 4.08e−6 | 0 | 4.4e−4 | yes |
| 1.5 | 0.09064 | 0.6222 | 1.147 | 1.465 | 6.86 | −0.6817 | 1.121 | 0.6246 | 0.7723 | 2.35e−3 | 0 | 2.9e−3 | yes |
| 2 | 1.342e−3 | 0.07418 | 0.6615 | 0.9272 | 55.3 | −1.285 | 0.5833 | 0.08598 | 1.286 | 0.0118 | 0 | 6.7e−3 | yes |
| 2.5 | 1.055e−5 | 1.727e−3 | 0.07751 | 0.689 | 164 | −1.811 | 0.05382 | 0.02011 | 1.811 | 0.0184 | 0 | 0.021 | yes |
| 3 | 5.707e−8 | 1.559e−5 | 1.488e−3 | 0.08118 | 273 | −2.168 | 9.64e−4 | 0.01529 | 2.168 | 0.0153 | 0 | 0.023 | yes |
| 3.5 | 2.593e−10 | 9.696e−8 | 1.937e−5 | 2.239e−3 | 374 | −2.541 | 1.24e−5 | 8.37e−4 | 2.541 | 8.36e−4 | 0 | 0.034 | yes |
| 4 | 8.066e−13 | 5.125e−10 | 1.635e−7 | 3.142e−5 | 635 | −2.832 | 1.05e−7 | 1.17e−5 | 2.832 | 1.17e−5 | 0 | 0.049 | yes |
| 4.5 | 3.179e−15 | 2.989e−12 | 1.056e−9 | 2.252e−7 | 940 | −3.106 | 6.76e−10 | 8.30e−8 | 3.106 | 8.30e−8 | 0 | 0.076 | yes |
| 5 | 1.023e−17 | 1.089e−14 | 5.329e−12 | 1.912e−9 | 1065 | −3.331 | 3.41e−12 | 7.01e−10 | 3.331 | 7.01e−10 | 0 | 0.070 | yes |
| 6 | 8.55e−23 | 1.552e−19 | 1.50e−16 | 7.836e−14 | 1816 | −3.798 | 9.59e−17 | 2.87e−14 | 3.798 | 2.87e−14 | 0 | 0.24 | no (5.4×) |
| 7 | 8.367e−28 | 1.888e−24 | 2.087e−21 | 1.698e−18 | 2256 | −4.155 | 1.34e−21 | 6.21e−19 | 4.155 | 6.21e−19 | 0 | 11 | no |
| 8 | 1.314e−32 | 3.046e−29 | 4.199e−26 | 3.81e−23 | 2318 | −4.509 | 2.69e−26 | 1.40e−23 | 4.509 | 1.40e−23 | 0 | 120 | no |
| 9 | 1.07e−35 | 2.183e−32 | 2.525e−29 | 1.11e−26 | 2040 | −4.822 | 1.62e−29 | 4.09e−27 | 4.822 | 4.09e−27 | 0 | 9.4e3 | no |
| 10 | 3.378e−38 | 7.16e−35 | 8.319e−32 | 1.16e−29 | 2119 | −5.112 | 5.34e−32 | 4.29e−30 | 5.112 | 4.29e−30 | 0 | 1.1e4 | no |

Both sides of 2, 3, 4, 5, 7, 8, 9 (1.99/2.01, …, 8.99/9.01) are in `data/tables.md`: all continuous through the prime
power, all with the same orderings and signs.

## Reading (not registered)
- Why J converges slowly: the brief's basis `(1 − u²)² Pₙ(u)` vanishes to second order at the window edges, while A₀'s
  ground state ≈ cosh(w/2) does not vanish there (the sign test's `Σ cₙPₙ = g/(1 − u²)²` peaks at u = ±1, 10⁵× its centre
  value). Rayleigh–Ritz then converges algebraically (≈ J^{−1.6} at x = 3.5). The plain-Legendre rerun (addendum P5,
  below) confirms this is part of it for x ≤ 6, but not the whole story for x ≥ 7.
- Correction (same day): the version of this bullet committed in 7e358a84 compared with even₀ = 2.487e−8 at x = 2.99
  from `2026-10-30_ground_state` as if it were this form in the plain basis. It is not: the plain-Legendre rerun gives
  6.08e−8 at J = 40 here. That receipt's band pencil truncates the t-integral at T = 45 with a constant tail shift, so
  the two numbers are not comparable; the comparison is withdrawn.
- A's even ground state at x = 9.5, J = 40 (both dps) shows 2 sign changes of `Σ cₙPₙ` at u ≈ ±1 at relative size
  2.6e−14; all other runs 0. Read as an edge artefact of the unconverged basis; it was not a registered test.
- The rerun with the plain Legendre basis was then done (coordinator, relayed: Tom doesn't want stops for it): addendum P5.

## Addendum P5 — plain Legendre basis Pₙ(w/a) (registered c7e75967 before computing)
`data/parity_gap_legendre.jsonl`, `data/tables_legendre.md`; same code, w-space archimedean term, criterion and grid.
Registered rule on this run alone: MIXED — converged (strict) at x = 1.05, 1.5, 1.99, 2, 2.01; no refutation.
- **P1:** holds in all 186 runs. Strict criterion met for x ≤ 2.01 (J 30 → 40 rel ≤ 5.7e−5 on every quantity). Each
  ordering against its own two eigenvalues' J-change: decided (≥ 10×) for **x ≤ 6** (ratios ≥ 3·10⁴ to x = 2.01, ≥ 900 to
  3, ≥ 34 to 5.01, 10.1 at 6); undecided for x ≥ 6.99 (ratios 0.1 … 3·10⁻⁵).
- **P2:** A₀ ground state even, simple, one-signed in every run; here the basis contains g itself, and min/max of g on
  [−a, a] is 0.29 (x = 1.05) … 0.66 (x = 10): positive, edge-heavy, close to cosh(w/2) (cos(φ₀, c) = 0.983 … 0.9992).
- **P3:** as on the edge basis: margin = A₀ gap − gain − loss; loss/A₀odd₀ = 0.9989 (3) … 0.99999 (10); margin/A₀ gap
  0.92 → 1.4e−35.
- Basis comparison at J = 40 (Rayleigh–Ritz: lower is better): plain/edge even₀ = 0.999 (1.05), 0.965 (2.99), 0.92 (5),
  0.86–0.99 (7–7.5), but 2.4–4.8 at 7.99–9.5 (the edge basis is lower there) and 0.88 at 10; odd₀ 0.87–1.03 except 6.5 (8.5) and 11.7 (9.5). For x ≥ 7.99 neither basis is
  near its limit. Unregistered: A's even ground state has 2 edge sign changes of relative size 4e−15 at x = 7.5, J = 30
  (both dps); all other runs 0.

| x | even₀ | odd₀ | even₁ | odd₁ | odd₀/even₀ | A₀ even₀ | A₀ odd₀ | gain | loss | rel ΔJ (all qty) | strict conv | ordering decided |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.05 | 1.614 | 2.742 | 3.241 | 3.582 | 1.699 | 1.520 | 2.742 | 0.0942 | 4.10e−6 | 2.7e−6 | yes | yes |
| 1.5 | 0.09028 | 0.6212 | 1.146 | 1.464 | 6.88 | −0.6828 | 0.6235 | 0.7731 | 2.36e−3 | 3.4e−6 | yes | yes |
| 2 | 1.329e−3 | 0.0731 | 0.6606 | 0.9262 | 55.0 | −1.286 | 0.0849 | 1.287 | 0.0118 | 1.4e−5 | yes | yes |
| 2.5 | 1.027e−5 | 1.691e−3 | 0.07648 | 0.6848 | 165 | −1.813 | 0.0201 | 1.813 | 0.0184 | 8.2e−4 | no | yes |
| 3 | 5.544e−8 | 1.495e−5 | 1.460e−3 | 0.07831 | 270 | −2.171 | 0.0151 | 2.171 | 0.0151 | 1.8e−3 | no | yes |
| 3.5 | 2.477e−10 | 9.275e−8 | 1.853e−5 | 2.158e−3 | 374 | −2.544 | 8.06e−4 | 2.544 | 8.06e−4 | 4.9e−3 | no | yes |
| 4 | 7.643e−13 | 4.783e−10 | 1.557e−7 | 2.965e−5 | 626 | −2.835 | 1.10e−5 | 2.835 | 1.10e−5 | 0.015 | no | yes |
| 4.5 | 2.910e−15 | 2.782e−12 | 9.955e−10 | 2.116e−7 | 956 | −3.110 | 7.80e−8 | 3.110 | 7.80e−8 | 0.018 | no | yes |
| 5 | 9.433e−18 | 9.876e−15 | 4.972e−12 | 1.733e−9 | 1047 | −3.334 | 6.35e−10 | 3.334 | 6.35e−10 | 0.028 | no | yes |
| 6 | 7.714e−23 | 1.395e−19 | 1.334e−16 | 7.109e−14 | 1808 | −3.803 | 2.60e−14 | 3.803 | 2.60e−14 | 0.24 | no | yes (10.1×) |
| 7 | 7.296e−28 | 1.663e−24 | 1.858e−21 | 1.488e−18 | 2279 | −4.160 | 5.44e−19 | 4.160 | 5.44e−19 | 16 | no | no |
| 8 | 3.379e−32 | 3.063e−29 | 4.124e−26 | 3.360e−23 | 907 | −4.515 | 1.23e−23 | 4.515 | 1.23e−23 | 2.6e3 | no | no |
| 9 | 3.298e−35 | 2.240e−32 | 2.904e−29 | 2.280e−26 | 679 | −4.828 | 8.37e−27 | 4.828 | 8.37e−27 | 1.8e4 | no | no |
| 10 | 2.975e−38 | 7.225e−35 | 9.494e−32 | 7.729e−29 | 2429 | −5.119 | 2.85e−29 | 5.119 | 2.85e−29 | 8.3e4 | no | no |

## Addendum P4/P5 — A₀ inertia, photon resolvents, Weinstein–Aronszajn, determinant lemma, secular zeros
Extra recorded quantities, not predictions (registered 6cb9223d, extended c7e75967). Full 31-row tables:
`data/tables_p4_edge2.md`, `data/tables_p4_legendre.md` (raw: `data/p4_*.jsonl`). The extras
stage recomputes the main eigenvalues: identical to the main runs digit for digit in 372 of 372 rows.
- **Inertia:** A₀'s even block has exactly one negative eigenvalue for every x ≥ 1.5 (none at x = 1.05, where A₀ even₀ =
  +1.52); the odd block has none anywhere. Same on both bases, every J and dps.
- **Resolvents:** R₊ → −½ and R₋ → +½. 1 + 2R₊ = F₊(0) is negative and tiny, tracking even₀(A): −0.137 (1.5), −1.2e−3 (2),
  −4.3e−8 (3), −6.6e−18 (5), −2.0e−38 (10, plain); 1 − 2R₋ = F₋(0) is positive and tiny, tracking odd₀(A). At x = 1.05,
  1 + 2R₊ = +1.063 (A₀ already positive). Overlap |⟨φ₀, c⟩| = 0.217 → 1.60, cosine with c 0.983 → 0.9992: A₀'s ground
  state is the photon direction.
- **Weinstein–Aronszajn (c):** predicted sign of min A₀ on c⊥ = directly computed sign in 372/372 runs (≥ 0 everywhere);
  the photon-free minimum is ≈ A₀'s μ₁ (0.0010 at 3, 5.3e−32/6.1e−32 at 10).
- **Determinant lemma:** where A₀'s even block has one negative eigenvalue (all x ≥ 1.5), even₀(A) ≥ 0 ⟺ 1 + 2R₊ ≤ 0
  agrees in every run (180/180 per basis; at 1.05 the lemma's hypothesis fails and A₀ > 0 directly).
- **Secular zeros (d):** the first zero of F₊ (on (μ₀, μ₁)) equals even₀(A) and that of F₋ (below μ₀) equals odd₀(A) to
  relative ≤ 7e−113 at dps 150 (bisection to working precision), every x, both bases.
- Convergence: R₊ itself is pinned at −½ (J-changes ≤ 1.3e−3); the informative 1 + 2R₊ and the photon-free minimum
  converge like even₀ and μ₁: the min on c⊥ to 3 digits for x ≤ 2.5 (plain) and only at x = 1.05 (edge).

| x (plain basis, J 40, dps 150) | A₀ μ₀ | A₀ μ₁ | A₀ odd μ₀ | #neg e,o | R₊ | 1 + 2R₊ | R₋ | 1 − 2R₋ | cos(φ₀,c) | min A₀ on c⊥ | WA | det | F₊/F₋ zero rel err |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.05 | 1.520 | 3.239 | 2.742 | 0,0 | 0.0315 | 1.063 | 8.4e−7 | 1.000 | 0.98326 | 3.203 | ✓ | n/a | 1e−150 |
| 1.5 | −0.6828 | 1.120 | 0.6235 | 1,0 | −0.5681 | −0.1362 | 2.0e−3 | 0.996 | 0.98429 | 1.085 | ✓ | ✓ | 2e−149 |
| 2 | −1.286 | 0.5822 | 0.0849 | 1,0 | −0.5006 | −1.20e−3 | 0.0704 | 0.859 | 0.98463 | 0.547 | ✓ | ✓ | 9e−148 |
| 3 | −2.171 | 9.46e−4 | 0.0151 | 1,0 | −0.5 | −4.25e−8 | 0.4997 | 6.7e−4 | 0.99363 | 9.46e−4 | ✓ | ✓ | 2e−144 |
| 4 | −2.835 | 9.96e−8 | 1.10e−5 | 1,0 | −0.5 | −5.5e−13 | 0.5 | 1.8e−8 | 0.99735 | 9.96e−8 | ✓ | ✓ | 4e−138 |
| 5 | −3.334 | 3.18e−12 | 6.35e−10 | 1,0 | −0.5 | −6.6e−18 | 0.5 | 3.4e−13 | 0.99718 | 3.18e−12 | ✓ | ✓ | 4e−135 |
| 6 | −3.803 | 8.53e−17 | 2.60e−14 | 1,0 | −0.5 | −5.3e−23 | 0.5 | 4.6e−18 | 0.99904 | 8.53e−17 | ✓ | ✓ | 1e−128 |
| 7 | −4.160 | 1.19e−21 | 5.44e−19 | 1,0 | −0.5 | −5.0e−28 | 0.5 | 5.2e−23 | 0.99796 | 1.19e−21 | ✓ | ✓ | 5e−123 |
| 8 | −4.515 | 2.64e−26 | 1.23e−23 | 1,0 | −0.5 | −2.3e−32 | 0.5 | 9.4e−28 | 0.99887 | 2.64e−26 | ✓ | ✓ | 2e−119 |
| 10 | −5.119 | 6.09e−32 | 2.85e−29 | 1,0 | −0.5 | −2.0e−38 | 0.5 | 2.1e−33 | 0.99923 | 6.09e−32 | ✓ | ✓ | 6e−113 |

Reading (not registered): on the even sector the whole question is one number. A₀ has a single negative direction
(≈ the photon cosh(w/2), eigenvalue ≈ −2‖c‖²), so by the determinant lemma even-sector positivity of the Weil form is
exactly 1 + 2R₊ ≤ 0, i.e. ⟨c, A₀⁻¹c⟩ ≤ −½; the computed value sits at −½ − O(even₀(A)), on the right side by a margin
that shrinks with x as even₀ does. On the odd sector A₀ is positive and positivity is 1 − 2R₋ ≥ 0, with R₋ → ½⁻.
