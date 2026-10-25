# forward_zeros: the zeros of the level's forward object 𝒮_p (2026-10-24 night)

The test launched in LIVE_PROOF.md §7.5 ("Correction (Tom, 2026-10-24 night: where they vanish is the zeros")).
Levels p = 5003, 20021, 50021, D = −108, the row family of `../brandt_rows/` (data from its caches
`rows_<p>.npz`; nothing there was regenerated or edited). Scripts and rerun commands: `README.md`. Every number
below names its script and log; the tables at the end are `tables.md` (`fz_tables.py`).

**Caveats, binding on every statement.** Boxes are finite: 0 < Im s ≤ 40 (zeros), (0, T_END] for θ, k ≤ 300
(Turán), M ≤ 6.2√p (Lee–Yang). GRH for L(η, s) (and RH for ζ_{ℚ(ω)}) is numerically verified far beyond height 40,
so nothing here is information about high zeros. Rates quoted "at t = 40" have not converged at p = 50021. The level
function is evaluated in float64 (relative accuracy ≈ 1e−11, checks below), the front on a 0.04 × 0.1 grid.

## Objects and conventions

* Rows: **η** (S(n) = ⟨P_η, T(n)P_η⟩ = G_η(n), photon weight 0 so S^c = S; D(n) = ⟨P_η, T(n) W P_η⟩ with W the
  Frobenius permutation fixing cell f = 0, 2, 2 at p = 5003, 20021, 50021 as chosen in `rows_afe.sage`), and
  **triv** (S^c(n) = G_0(n) − 216σ'(n)/(p−1), recomputed exactly from the integer columns; D = S).
* **η̄ is identical to η** at all three levels: S_η̄ = S_η and D_η̄ = D_η coefficient by coefficient
  (`fz_theta.py`, `theta.log`, line 1 per level). Everything said for η holds verbatim for η̄.
* θ_X(t) = Σ_n X(n) e^{−2πnt/√p}. **Fricke, measured:** θ_S(1/y) = **+** y² θ_D(y), deviation ≤ 1.4e−15 of the
  S-sum's absolute size over y ∈ [1, 4] for every row and level (`fz_theta.py`, `theta.log`). This is rows_afe's
  Λ = Ssum − ε·Dsum with ε = −1; with D as stored in `rows_<p>.npz` the sign in "θ_S(1/y) = −y²θ_D(y)" is +.
* For η the functional equation is **not self-dual**: Λ_S(s) = Λ_D(2 − s), with D ≠ S (D(n) = 0 for n ≤ N,
  first D(n0) at n0 = N + 1 = 47, 186, 464 with D(n0) = 4, 4, 8). Hence on Re s = 1, Λ_S(1 + it) =
  conj Λ_D(1 + it): equal modulus, not real. For triv, D = S and Λ(s) = Λ(2 − s), real on Re s = 1.
* Λ_p(s) = ∫_0^∞ θ_S(t) t^{s−1} dt = Γ(s)(√p/2π)^s 𝒮_p(s); F_p = 𝒮_p/6; L(η, s) = ζ_{ℚ(∛2)}(s)/ζ(s) from PARI
  `lfundiv(lfuncreate(x^3-2), lfuncreate(1))` (conductor 108, gammaV [0, 1], the Dokchitser normalization);
  its 41 zeros ½ + iγ with γ ≤ 40 from `lfunzeros` (first 2.821614, 4.540121, 6.143494).

**Evaluation of Λ_p (`fz_common.QR`).** The exact split Mellin integral of `rows_afe.sage` with a complex split
point A e^{iα}: Λ(s) = e^{iαs}∫_A^∞ θ_S(re^{iα}) r^{s−1}dr + e^{−iα(2−s)}∫_{1/A}^∞ θ_D(re^{−iα}) r^{1−s}dr
(= Ssum(s; Ae^{iα}) − ε Dsum(s; Ae^{iα})), Gauss–Legendre (20-point panels) in u = log r, θ by direct sums to
1e−24; α = π/2 − min(π/2, 8/t_top) per band of height 5. Checks (`fz_zeros.sage`, `zeros_<p>.log`):
* α-independence on the 7 band-overlap rows (200 σ each): ≤ 4.5e−12 relative, all rows and levels;
* A-independence, A = 1.3 vs 1 (20 σ × every 25th t, per band): ≤ 1.1e−11;
* against rows_afe's real-A incomplete-Γ split in mpmath (dps 25 + 0.68|t|, triv with exact rationals) at
  0.55, 0.8+3i, 1.3+7i, 0.5+14.3i, 1+27.7i, 0.25+39.9i: ≤ 2.9e−13 relative;
* F_p − L(η) at s = 0.557 + 0.011i: 6.73e−5, 1.24e−8, 1.76e−12 (`front.log`), reproducing STRIP_RESULTS.md's
  6.8e−5, 1.3e−8, 1.8e−12 at s = 0.55.

## 1. The cusp theta θ_S^c(t) (`fz_theta.py`, `theta.log`, `theta.json`)

Grid: 60001 log-spaced t on [1e−4, T_END] (T_END = 7788, 15579, 24625: where θ < e^{−690}); analytic (term-wise)
derivatives; direct sum for t > 8, Fricke for t < 0.2, the better-conditioned side between (largest cancellation
factor used: 2.04).

* **Sign: θ_S^c > 0 on the whole grid, for η and triv at all three levels. No sign change on (0, 40] or on
  (0, T_END].**
* **η: log θ is concave in t** on (0, 40] (max (log θ)'' = −1.6e−10, −1.7e−6, −3.4e−5, attained at t ≈ 40 where
  log θ becomes linear) and **concave in u = log t** on the whole range (max (log φ)''(u) = −0.9109 at all three
  levels, at t = 6.81, 13.6, 21.5 ∝ √p: θ_η is a function of t/√p there).
* **triv: log θ is not concave in t** (fails on t ∈ [0.073, 39.2], [0.037, 40], [0.023, 40]; max (log θ)'' = 49,
  195, 485) but **is concave in u** (max (log φ)'' = −0.0197, −0.0392, −0.0211).
* Decay, large t: θ ~ S(1) e^{−2πt/√p}; −(log θ)' at t = 40: η 0.088831, 0.044399, 0.027894 against
  2π/√p = 0.088831, 0.044406, 0.028093 (50021 not converged at 40; converged at T_END: 0.028093).
* Decay, small t: θ ~ D(n0) t^{−2} e^{−2πn0/(√p t)}: t²(log θ)' at t = 1e−4: η 4.1749, 8.2592, 13.035 against
  2πn0/√p = 4.1751, 8.2594, 13.035 (n0 = 47, 186, 464); triv 0.08863, 0.04421, 0.02789 against 2π/√p (n0 = 1).
  The η rows' small-t rate 2πn0/√p ≈ 2π√p/108 grows with p; this is the window vanishing D(n) = 0, n ≤ N.

## 2. The zeros of Λ_p in 0 < Re s < 2, 0 < Im s ≤ 40 (`fz_zeros.sage`, `fz_front.sage`)

Grid argument principle on σ = −0.993 + 0.02a (a < 200), t = 0.011 + 0.02b (b ≤ 2015), Newton refinement with
analytic Λ' (|Λ/Λ'| < 1e−13), every zero inside its cell, all simple; the zero count equals an independent winding
on the boundary of [0.001, 1.999] × [0.001, 40] (step 0.004) at every (p, row). No real zeros on [−1, 3]
(no sign change of Λ). Largest phase step across a grid cell edge 3.14 rad (edges passing close to a zero);
the cell totals agree with the boundary windings (step ≤ 0.2 rad).

**Counts** (T2 below): η 39, 40, 41; triv 65, 74, 80. The Riemann–von Mangoldt main terms at T = 40 are
66.3 / 75.1 / 81.0 for a degree-2 function of conductor p and 41.6 for conductor 108. **The triv row has the
conductor-p count; the η row has L(η)'s count** (L(η) has 41 zeros with γ ≤ 40).

**triv: all 65, 74, 80 zeros lie on Re s = 1** (|Re ρ − 1| < 1e−10), none off the line in the extended box
[−0.993, 2.987] × (0, 40.3] (one further zero each at 1 + 40.02i, 40.11i, 40.20i).

**η: no zero on or near Re s = 1.** All zeros have 0.387 ≤ Re ρ ≤ 0.716 (5003), 0.409 ≤ Re ρ ≤ 0.687 (20021),
0.397 ≤ Re ρ ≤ 0.584 (50021) inside the rectangle; one more η zero at 20021 lies at −0.0705 + 34.5687i (Re s < 0);
none in [2, 3]. Per height band the η counts are (6, 10, 11, 12) at 5003, (6, 10, 12, 12) + the Re s < 0 zero at
20021, and (6, 10, 12, 13) at 50021, which is L(η)'s (6, 10, 12, 13).

**The front** (T3): region where |F_p − L(η)| < 1e−6. At 5003 it is **empty** (|F − L| ≥ 1e−6 already at t = 0.011
at every grid σ ∈ [0, 2]); at 20021 it reaches t = 3.11 at σ = ½, 5.01 at σ = 1, min 1.91 (σ ≈ 0); at 50021 t = 9.71 at
σ = ½, 12.5 at σ = 1, 19.9 at σ = 2, min 7.51 (σ ≈ 0). Area fraction of [0, 2] × (0, 40.3]: 0, 0.130, 0.315.
At 1e−3: t_f(½) = 2.11, 8.81, 16.2.

**Classification of the η zeros** (`front.log`; "near" = within 0.05 of ½ + iγ, one-to-one):

| p | zeros | in front (1e−6) | on Re s = 1 | near ½ + iγ_η | elsewhere | max Re ρ | max Re ρ in front |
|---|---|---|---|---|---|---|---|
| 5003 | 39 | 0 | 0 | 7 | 32 | 0.716001 | (front empty) |
| 20021 | 40 | 1 | 0 | 24 | 16 | 0.686543 | 0.49999980 |
| 50021 | 41 | 5 | 0 | 27 | 14 | 0.584292 | 0.50000005 |

The zeros in the front sit at ½ + iγ: |ρ − (½ + iγ_1)| = 2.2e−7 at 20021; at 50021 the five front zeros
(γ_1..γ_5) are within 4.8e−8 in real part and 8.8e−9 in imaginary part, γ_1 within 3.5e−11.

**How the other zeros move with p** (T4, nearest Λ_p zero to each ½ + iγ_j): the offset shrinks with p, fastest at
low height. γ_1: 9.0e−4 → 2.2e−7 → 3.5e−11; γ_6 = 9.764: 8.5e−2 → 5.1e−4 → 2.2e−7; γ_10 = 13.93: 4.6e−2 → 1.0e−2
→ 1.5e−5; γ_15 = 19.10: 2.1e−1 → 1.1e−1 → 4.3e−3. Above t ≈ 22 at 50021 the offsets are 1e−2 to 1e−1 and not yet
monotone in p. Max |Re ρ − ½| by band (0,10] / (10,20] / (20,30] / (30,40]: 5003 0.060 / 0.204 / 0.216 / 0.191;
20021 3.2e−4 / 0.077 / 0.062 / 0.187; 50021 2.1e−7 / 2.7e−3 / 0.103 / 0.077. The "elsewhere" zeros are the
not-yet-converged images of L(η)'s zeros above the front (32 → 16 → 14), scattered in 0.39 ≤ Re s ≤ 0.72, plus
the one Re s < 0 zero at 20021.

**triv against its window object.** F_p^0 = 𝒮_p^c/6 against L0c(s) = ζ_{ℚ(ω)}(s)(1 + 2·4^{−s})(1 − 3^{−s} +
3·9^{−s}) − (36/(p−1))ζ(s)ζ(s−1)(1 − p^{1−s}) (the window coefficients of S^c/6): |F^0 − L0c| = 10.9, 19.8, 29.5 at
0.557 + 0.011i and ≥ 1e−3 at every grid point with Re s < 1.4 (20021, 50021) or < 1.7 (5003) (`front.log`; coarse map `fz_triv_map.sage`, `triv_map.log`). **The
trivial row has no front**: L0c has a pole at s = 1, 𝒮_p^c is entire, and the photon-subtracted row is a conductor-p
object, as its zero count says.

## 3. Pólya on the line Re s = 1 (`fz_polya.sage`, `polya.log`, `polya.json`)

φ(u) = θ_S(e^u)e^u is real. By Fricke, φ(−u) = θ_D(e^u)e^u; the even part φ_e has transform A(1 + it) =
Re Λ(1 + it) (A(s) = (Λ_S(s) + Λ_D(s))/2, self-dual), the odd part gives i·Im Λ(1 + it) (B(s) = (Λ_S − Λ_D)/2i).

* **triv: φ is even** (‖φ_o‖₁/‖φ_e‖₁ = 1.9e−16, 2.3e−16, 1.5e−16), **positive** on ℝ, **log-concave** in u
  (max (log φ)'' = −0.0197, −0.0392, −0.0211). Turán inequalities b_k² ≥ (2k−1)/(2k+1) b_{k−1}b_{k+1}
  (b_k = ∫u^{2k}φ) **hold for k = 1..300**, log-margins 0.31 (k = 1) decreasing to 0.0025 (k = 300), ≈ 0.75/k.
  Laguerre inequality f'² − f f'' ≥ 0 for f(t) = Λ(1 + it) **holds** on (0, 40] (step 0.002; min relative margin
  0.530, 0.532, 0.541). Real zeros of f on (0, 40]: 65, 74, 80 = all zeros in the box (§2).
* **η: φ is not even**: ‖φ_o‖₁/‖φ_e‖₁ = 0.995, 1.000, 1.000 (φ and φ(−u) have almost disjoint mass: φ peaks at
  u = 2.435, 3.128, 3.586 and φ(−u) is e^{−2πn0 e^{u}/√p}-small there). φ > 0 and log φ is concave (max −0.911),
  but Pólya's hypothesis (evenness) fails, Λ(1 + it) is not real, and no η zero lies on Re s = 1 (§2).
  The even part φ_e is positive but **bimodal, not log-concave** (fails on |u| < 0.378, 0.223, 0.157; max
  (log φ_e)'' = 12.9, 59.5, 156). Nevertheless: Turán holds for φ_e for k ≤ 300 (same margins as triv for k ≥ 20),
  Laguerre holds for Re Λ(1 + it) (min relative 0.684, 0.731, 0.765), and **A and B have only real zeros in the
  box**: 65 / 74 / 80 sign changes each on (0, 40], equal to their grid counts in [0.01, 1.99] × (0, 40] (none off
  the line), and the zeros of A and B **interlace** at all three levels (Hermite–Biehler).
  Consistently, |Λ_D(s)/Λ_S(s)| < 1 on Re s > 1 (grid max 0.956, 0.942, 0.934 at σ = 1.01; ≤ 0.0114, 0.0029,
  0.0012 at σ = 1.99) and > 1 on Re s < 1 (grid min 1.047, 1.061, 1.071): Λ_S(1 + it) is a Hermite–Biehler
  function in t with all its zeros on the side Re s < 1.
* Which of Pólya's conditions hold: positive — yes (both rows); even — triv yes, η no (η's even part yes);
  log-concave — φ yes (both rows), φ_e of η no. Positive + even + log-concave is not by itself one of Pólya's
  sufficient conditions; the measured necessary conditions (Turán k ≤ 300, Laguerre on (0, 40]) hold wherever tested.

## 4. Lee–Yang partition and the truncated Dirichlet polynomial (`fz_leeyang.sage`, `leeyang.log`, `leeyang.json`)

Z_M(z) = Σ_{n≤M} c_n z^n with c_n = S^c(n), M ∈ {N, ⌊√p⌋, ⌊6.2√p⌋}; roots by PARI `polroots` (120 digits) on
the exact integer polynomial; Z = g(z²) + z h(z²).

* **Support.** For η, c_n ≠ 0 on the window only for n ≡ 1 (mod 6) (θ_η = η(6τ)η(18τ)); beyond the window the
  fraction of nonzero c_n with n ≡ 1 mod 6 is 0.169, 0.169, 0.168. So **for M ≤ N the η partition is purely odd:
  g ≡ 0**, Z_M = z·H(z⁶) — the degenerate case opposite to the thesis's h ≡ 0 (`WeilParity`). triv: all residues.
* **No Lee–Yang circle.** Zeros with ||z| − 1| < 1e−8: η 0 of 42 (5003, M = N), 18 of 180 (20021, M = N),
  0 of 462 (50021, M = N); triv 0 in every case. Every on-circle zero found is an exact root of unity from a
  cyclotomic factor of the integer polynomial (20021, M = 141: Φ4Φ12; M = 185: Φ1Φ2Φ3Φ6Φ8Φ24; 5003, M = 70: z = −1;
  20021, M = 877: z = 1). The zeros accumulate on |z| = 1 as M grows (median |log|z||: η 4.7e−2 → 4.2e−3 at 5003,
  7.9e−3 → 1.6e−3 at 50021), on both sides (e.g. 50021, M = 1386: 743 inside, 642 outside), as for any truncated
  power series of radius 1.
* **Ratio |h/g| on |w| = 1**: η, M ≤ N: g ≡ 0 (ratio infinite). Longer cutoffs: η min 0.0040–0.243, max 277–643
  (and ∞ where g vanishes on the circle); fraction of the circle with |h| < |g| 0.085–0.289. triv: min 0.0013–0.0173,
  max 7.9–189, fraction 0.65–0.81. No bound |h| ≤ c|g| holds on the circle for any row or cutoff.
* **Dirichlet polynomial** P(s) = Σ_{n≤⌊√p⌋} c_n n^{−s}: zeros in 0 < Re s < 2, Im ≤ 40: η 21, 26, 28; triv 25,
  27, 29 (Re ranges η [−2.38, 0.62], [−1.51, 0.66], [−1.48, 0.68]). Distance from each zero of 𝒮_p to the nearest
  zero of P: min 0.081 / 0.054 / 0.052 (η), 0.078 / 0.115 / 0.064 (triv); median 0.29–0.52. **No zero of 𝒮_p is
  within 0.05 of a zero of P.**

## 5. Reading (numbers only)

Within its front the η-row forward object 𝒮_p has zeros only at ½ + iγ_η: one zero at 20021 (Re ρ − ½ = −2.0e−7),
five at 50021 (|Re ρ − ½| ≤ 4.8e−8); at 5003 the 1e−6 front is empty. So inside the front 𝒮_p ≠ 0 for
Re s > θ_p with θ_p = ½ + 2e−7 (20021), ½ + 5e−8 (50021), undefined (5003); the front reaches t = 3.1 and 9.7 on
Re s = ½. Over the whole box 0 < Im s ≤ 40, beyond the front, the η zeros satisfy Re ρ ≤ 0.716, 0.687, 0.584,
there is no zero with Re s ≥ 1 at any level, the zero count is L(η)'s (39, 40, 41 against 41), and the zeros
approach ½ + iγ_η as p grows (offset at γ_1: 9.0e−4, 2.2e−7, 3.5e−11). Positivity structures: θ_S^c > 0 on (0, ∞) for
every row and level; log θ concave in t for η (not for triv); log φ concave in u = log t for every row; φ even only
for triv. For triv every zero in the box (65, 74, 80) is on Re s = 1, with Turán (k ≤ 300) and Laguerre holding. For
η, Pólya does not apply to φ (not even) and its zeros are off its line, near Re s = ½; the even and odd parts' transforms
have only real, interlacing zeros on Re s = 1 (65/74/80 each) and |Λ_D/Λ_S| < 1 on Re s > 1 (Hermite–Biehler) in the
box, although φ_e is not log-concave. Lee–Yang: no circle property for any row or cutoff (on-circle zeros only from
exact cyclotomic factors), the η window partition has g ≡ 0, and the truncated Dirichlet polynomial's zeros are not
near 𝒮_p's (≥ 0.05). Caveats: heights ≤ 40 only, where GRH for L(η) is already known numerically; the front and all
rates are finite-p measurements with the large-t rate at p = 50021 unconverged at t = 40; Turán only to k = 300,
margin falling like 0.75/k; the classification "near" uses a 0.05 radius.

---

### T1. theta_S^c on (0, oo) (`fz_theta.py`, `theta.log`)

| p | row | sign on (0, T_END] | sign changes | log-concave in t on (0,40] | log-concave in u = log t (all t) | max (log phi)''(u) | large-t rate (at 40 / asymptote 2pi/sqrt p) | small-t rate t^2 (log th)' at 1e-4 / asymptote 2pi n0/sqrt p |
|---|---|---|---|---|---|---|---|---|
| 5003 | eta | + (T_END = 7788) | none | yes (max -1.6e-10) | yes | -0.9109 (t = 6.81) | 0.088831 / 0.088831 | 4.1749 / 4.1751 (n0 = 47, D(n0) = 4) |
| 5003 | triv | + (T_END = 7788) | none | no: fails on t in [0.0734, 39.2] (max 49.1) | yes | -0.01971 (t = 1) | 0.08879 / 0.088831 | 0.088631 / 0.088831 (n0 = 1, D(n0) = 5.95682) |
| 20021 | eta | + (T_END = 15579) | none | yes (max -1.7e-06) | yes | -0.9109 (t = 13.6) | 0.044399 / 0.044406 | 8.2592 / 8.2594 (n0 = 186, D(n0) = 4) |
| 20021 | triv | + (T_END = 15579) | none | no: fails on t in [0.0367, 40] (max 195) | yes | -0.03923 (t = 0.397) | 0.046263 / 0.044406 | 0.044206 / 0.044406 (n0 = 1, D(n0) = 5.98921) |
| 50021 | eta | + (T_END = 24625) | none | yes (max -3.4e-05) | yes | -0.9109 (t = 21.5) | 0.027894 / 0.028093 | 13.035 / 13.035 (n0 = 464, D(n0) = 8) |
| 50021 | triv | + (T_END = 24625) | none | no: fails on t in [0.0232, 40] (max 485) | yes | -0.02114 (t = 0.256) | 0.03634 / 0.028093 | 0.027893 / 0.028093 (n0 = 1, D(n0) = 5.99568) |

### T2. Zeros of Lambda_p in 0 < Re s < 2, 0 < Im s <= 40 (`fz_zeros.sage`, `fz_front.sage`)

| p | row | zeros (grid + Newton) | boundary winding | smooth count, conductor p / conductor 108 | on Re s = 1 | near 1/2 + i gamma_eta (<0.05) | elsewhere | in front (1e-6) | Re rho: min / max | zeros in [-1,0] or [2,3] |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | eta | 39 | 39.0000 | 66.3 / 41.6 | 0 | 7 | 32 | 0 | 0.387249 / 0.716001 | 0 |
| 5003 | triv | 65 | 65.0000 | 66.3 / 41.6 | 65 | n/a | n/a | 0 | 1.000000 / 1.000000 | 0 |
| 20021 | eta | 40 | 40.0000 | 75.1 / 41.6 | 0 | 24 | 16 | 1 | 0.408581 / 0.686543 | 1 |
| 20021 | triv | 74 | 74.0000 | 75.1 / 41.6 | 74 | n/a | n/a | 0 | 1.000000 / 1.000000 | 0 |
| 50021 | eta | 41 | 41.0000 | 81.0 / 41.6 | 0 | 27 | 14 | 5 | 0.396661 / 0.584292 | 0 |
| 50021 | triv | 80 | 80.0000 | 81.0 / 41.6 | 80 | n/a | n/a | 0 | 1.000000 / 1.000000 | 0 |

### T3. The front |F_p - L(eta)| < eps, eta row (`fz_front.sage`); t_f(sigma) = first height where it fails

| p | |F-L| at 0.557+0.011i | eps | t_f at sigma = 0 / 0.5 / 1 / 1.5 / 2 | min t_f on [0,2] | area fraction of [0,2]x(0,40.3] |
|---|---|---|---|---|---|
| 5003 | 6.73e-05 | 1e-03 | 1.21 / 2.11 / 3.61 / 5.91 / inf | 1.21 | 0.156 |
| 5003 | 6.73e-05 | 1e-06 | 0.01 / 0.01 / 0.01 / 0.01 / 0.01 | 0.01 | 0.000 |
| 5003 | 6.73e-05 | 1e-09 | 0.01 / 0.01 / 0.01 / 0.01 / 0.01 | 0.01 | 0.000 |
| 20021 | 1.24e-08 | 1e-03 | 6.61 / 8.81 / 12.01 / 32.01 / inf | 6.61 | 0.455 |
| 20021 | 1.24e-08 | 1e-06 | 1.91 / 3.11 / 5.01 / 7.21 / 10.21 | 1.91 | 0.130 |
| 20021 | 1.24e-08 | 1e-09 | 0.01 / 0.01 / 0.01 / 0.01 / 2.71 | 0.01 | 0.008 |
| 50021 | 1.76e-12 | 1e-03 | 13.21 / 16.21 / 20.41 / inf / inf | 13.21 | 0.620 |
| 50021 | 1.76e-12 | 1e-06 | 7.51 / 9.71 / 12.51 / 15.61 / 19.91 | 7.51 | 0.315 |
| 50021 | 1.76e-12 | 1e-09 | 2.91 / 4.41 / 6.51 / 8.71 / 11.61 | 2.91 | 0.165 |

### T4. eta row: the zero of Lambda_p nearest to each zero 1/2 + i gamma of L(eta), gamma <= 40 (`front.json`)

Entries: Re rho - 1/2, Im rho - gamma (nearest zero of Lambda_p to 1/2 + i gamma; no one-to-one constraint).

| j | gamma | p = 5003 | p = 20021 | p = 50021 |
|---|---|---|---|---|
| 1 | 2.821614 | +5.84e-04, -6.80e-04 | -1.99e-07, -8.47e-08 | +2.26e-11, -2.62e-11 |
| 2 | 4.540121 | +1.93e-03, -3.97e-03 | -8.45e-07, +1.30e-06 | -2.83e-10, -3.33e-11 |
| 3 | 6.143494 | +7.54e-03, -1.67e-02 | +5.59e-06, +9.78e-06 | +3.03e-10, +2.47e-09 |
| 4 | 7.206552 | +3.40e-02, -5.24e-03 | +6.55e-06, +3.46e-05 | +2.38e-09, +8.81e-09 |
| 5 | 8.645382 | +5.71e-02, +2.66e-03 | +1.07e-04, +9.36e-05 | +4.78e-08, +2.23e-10 |
| 6 | 9.764363 | +6.03e-02, +6.05e-02 | +3.18e-04, +4.01e-04 | +2.09e-07, -6.71e-08 |
| 7 | 10.663374 | -2.96e-02, +6.20e-02 | -8.80e-05, +9.73e-04 | +5.23e-07, +2.82e-08 |
| 8 | 12.113934 | +1.88e-02, +9.60e-03 | +2.14e-03, +2.99e-03 | +8.36e-07, -2.86e-06 |
| 9 | 12.811479 | +1.22e-02, +5.90e-02 | -4.19e-03, +5.30e-03 | +6.50e-06, -2.01e-06 |
| 10 | 13.928363 | -2.93e-02, +3.54e-02 | -7.69e-03, +6.83e-03 | +1.26e-05, -8.80e-06 |
| 11 | 14.995070 | +3.24e-02, -3.60e-02 | -1.88e-02, +8.30e-03 | +3.34e-05, -3.21e-05 |
| 12 | 15.915924 | +1.18e-01, +5.32e-02 | -3.29e-02, -1.08e-02 | +1.05e-04, -5.36e-05 |
| 13 | 16.882366 | +5.87e-02, +1.62e-01 | -2.92e-02, -4.12e-02 | +2.82e-04, -9.33e-05 |
| 14 | 17.651464 | -5.87e-02, +5.73e-02 | +2.02e-02, -4.08e-02 | +4.28e-04, +2.03e-04 |
| 15 | 19.097667 | +2.04e-01, -6.94e-02 | -1.48e-02, -1.05e-01 | +2.72e-03, -3.38e-03 |
| 16 | 19.328963 | +2.04e-01, -3.01e-01 | +7.66e-02, +4.90e-02 | +2.75e-04, +5.37e-03 |
| 17 | 20.527639 | +1.48e-02, +1.86e-01 | +2.14e-02, +8.89e-04 | +2.23e-03, +3.14e-03 |
| 18 | 21.441233 | +5.06e-02, +2.52e-01 | +1.19e-02, -8.59e-03 | +2.31e-03, +7.03e-03 |
| 19 | 22.451643 | +1.94e-01, +1.93e-01 | +2.61e-02, -3.83e-02 | +8.24e-03, +2.14e-02 |
| 20 | 22.926904 | +1.94e-01, -2.82e-01 | +3.84e-02, +2.88e-02 | -2.87e-02, +7.04e-03 |
| 21 | 24.120221 | +1.93e-01, +4.36e-01 | +2.37e-02, +3.91e-03 | -2.63e-02, +2.71e-02 |
| 22 | 24.808832 | +1.93e-01, -2.52e-01 | +1.27e-02, +5.71e-03 | -5.47e-02, -1.65e-02 |
| 23 | 25.849291 | +1.05e-01, -3.20e-01 | +3.14e-02, -2.05e-02 | -1.03e-01, -4.62e-02 |
| 24 | 26.375988 | +1.94e-01, -3.72e-02 | +2.85e-02, +3.24e-02 | +4.26e-02, -9.15e-02 |
| 25 | 27.378830 | +1.83e-02, -1.45e-01 | +1.17e-02, +1.31e-02 | +2.45e-02, -7.38e-02 |
| 26 | 28.233923 | +1.25e-01, -1.56e-01 | +1.33e-02, -1.08e-02 | +5.73e-02, -6.22e-02 |
| 27 | 29.070398 | +7.93e-02, -1.44e-01 | +5.19e-02, -2.14e-02 | +8.43e-02, -3.83e-02 |
| 28 | 29.718677 | +2.16e-01, -8.82e-02 | +6.15e-02, +4.19e-02 | +7.26e-02, +3.54e-02 |
| 29 | 30.514041 | +1.81e-01, +3.67e-02 | +1.91e-02, +5.51e-02 | +2.68e-02, +3.45e-02 |
| 30 | 31.681991 | +1.91e-01, -7.74e-02 | +3.65e-02, -4.20e-03 | +2.45e-02, -2.55e-02 |
| 31 | 32.099164 | +1.46e-01, +1.92e-01 | +6.71e-02, +4.82e-02 | +5.40e-02, +1.71e-02 |
| 32 | 32.834616 | -1.31e-02, +1.63e-01 | +4.32e-02, +1.24e-01 | +4.13e-02, +3.51e-02 |
| 33 | 33.978806 | -1.13e-01, +7.66e-02 | +1.87e-01, +1.38e-01 | +7.74e-02, -1.48e-03 |
| 34 | 34.401063 | +9.81e-02, -6.25e-02 | +1.87e-01, -2.84e-01 | +2.84e-03, +8.33e-02 |
| 35 | 35.477074 | +1.30e-01, -2.63e-02 | -5.75e-02, -1.90e-01 | +2.78e-02, +2.33e-02 |
| 36 | 36.011651 | +1.67e-01, +1.35e-01 | +5.44e-02, +5.81e-03 | +1.88e-02, +3.70e-02 |
| 37 | 36.779205 | +1.08e-01, +2.52e-01 | -9.14e-02, -3.36e-02 | +2.06e-02, +4.62e-02 |
| 38 | 37.718355 | +1.59e-01, +2.89e-01 | -3.43e-02, -1.34e-01 | +3.30e-02, +5.02e-02 |
| 39 | 38.427427 | +1.59e-01, -4.21e-01 | +6.02e-02, -7.10e-02 | +1.21e-03, +6.08e-02 |
| 40 | 39.148182 | -7.49e-03, -2.62e-01 | +4.03e-02, -6.10e-02 | +2.32e-03, +4.17e-02 |
| 41 | 39.726455 | +4.50e-02, -2.61e-01 | +8.65e-02, -6.95e-03 | -1.47e-02, +4.44e-02 |

Max |Re rho - 1/2| over the eta-row zeros, by height band:

| p | t in (0,10] | (10,20] | (20,30] | (30,40] |
|---|---|---|---|---|
| 5003 | 6.03e-02 (6 zeros) | 2.04e-01 (10 zeros) | 2.16e-01 (11 zeros) | 1.91e-01 (12 zeros) |
| 20021 | 3.18e-04 (6 zeros) | 7.66e-02 (10 zeros) | 6.15e-02 (12 zeros) | 1.87e-01 (12 zeros) |
| 50021 | 2.09e-07 (6 zeros) | 2.72e-03 (10 zeros) | 1.03e-01 (12 zeros) | 7.74e-02 (13 zeros) |

### T5. Polya on the line Re s = 1 (`fz_polya.sage`, `polya.log`)

| p | row | ||phi_o||/||phi_e|| | phi > 0 | log phi concave (u) | log phi_e concave (u) | Turan k<=300 (min log-margin) | Laguerre on f = Re Lambda(1+it) | real zeros of A / B on (0,40] | A, B interlace | zeros of A off the line | max |Lambda_D/Lambda_S| on Re s>1 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | triv | 1.89e-16 | yes | yes (max -0.0197) | yes | holds (0.00249 at k=300) | holds (min rel 0.530) | 65 / (B = 0) | n/a | 0 | n/a |
| 5003 | eta | 9.95e-01 | yes | yes (max -0.911) | no, fails on |u| < 0.378 (max 12.9) | holds (0.00249 at k=300) | holds (min rel 0.684) | 65 / 65 | True | 0 | 0.9555 |
| 20021 | triv | 2.33e-16 | yes | yes (max -0.0392) | yes | holds (0.00255 at k=300) | holds (min rel 0.532) | 74 / (B = 0) | n/a | 0 | n/a |
| 20021 | eta | 1.00e+00 | yes | yes (max -0.911) | no, fails on |u| < 0.223 (max 59.5) | holds (0.00255 at k=300) | holds (min rel 0.731) | 74 / 74 | True | 0 | 0.9424 |
| 50021 | triv | 1.53e-16 | yes | yes (max -0.0211) | yes | holds (0.00259 at k=300) | holds (min rel 0.541) | 80 / (B = 0) | n/a | 0 | n/a |
| 50021 | eta | 1.00e+00 | yes | yes (max -0.911) | no, fails on |u| < 0.157 (max 156) | holds (0.00259 at k=300) | holds (min rel 0.765) | 80 / 80 | True | 0 | 0.9338 |

### T6. Lee-Yang partition Z_M(z) = sum_{n<=M} c_n z^n = g(z^2) + z h(z^2) (`fz_leeyang.sage`, `leeyang.log`)

| p | row | M | deg | zeros with ||z|-1| < 1e-8 / 1e-3 / 1e-2 | inside / outside | |z| range | g = 0? | |h/g| on |w|=1: min / max | frac. circle |h|<|g| |
|---|---|---|---|---|---|---|---|---|---|
| 5003 | eta | 46 | 42 | 0 / 0 / 0 | 30 / 12 | [0.9397, 1.0482] | yes | inf (g = 0) | 0.000 |
| 5003 | eta | 70 | 69 | 1 / 1 / 13 | 36 / 32 | [0.9360, 2.9806] | no | 0.243 / 277 | 0.085 |
| 5003 | eta | 438 | 437 | 0 / 62 / 328 | 264 / 173 | [0.9366, 1.5776] | no | 0.00609 / 1.6e+301 | 0.289 |
| 5003 | triv | 46 | 45 | 0 / 0 / 4 | 30 / 15 | [0.7182, 1.8290] | no | 0.0173 / 38.4 | 0.814 |
| 5003 | triv | 70 | 69 | 0 / 2 / 14 | 38 / 31 | [0.7182, 2.2471] | no | 0.0103 / 7.88 | 0.720 |
| 5003 | triv | 438 | 437 | 0 / 46 / 327 | 277 / 160 | [0.7182, 2.9784] | no | 0.00372 / 15.6 | 0.780 |
| 20021 | eta | 141 | 138 | 6 / 6 / 42 | 66 / 66 | [0.9606, 1.1392] | yes | inf (g = 0) | 0.000 |
| 20021 | eta | 185 | 180 | 18 / 18 / 78 | 72 / 90 | [0.9633, 1.1021] | yes | inf (g = 0) | 0.000 |
| 20021 | eta | 877 | 876 | 1 / 235 / 755 | 475 / 400 | [0.9614, 1.2206] | no | 0.00399 / 303 | 0.196 |
| 20021 | triv | 141 | 140 | 0 / 6 / 58 | 74 / 66 | [0.7172, 3.3745] | no | 0.0136 / 58.8 | 0.649 |
| 20021 | triv | 185 | 184 | 0 / 18 / 100 | 100 / 84 | [0.7172, 2.0291] | no | 0.00219 / 66.4 | 0.671 |
| 20021 | triv | 877 | 876 | 0 / 280 / 779 | 570 / 306 | [0.7172, 3.4227] | no | 0.00351 / 189 | 0.737 |
| 50021 | eta | 223 | 222 | 0 / 12 / 138 | 114 / 108 | [0.9646, 1.0790] | yes | inf (g = 0) | 0.000 |
| 50021 | eta | 463 | 462 | 0 / 72 / 312 | 246 / 216 | [0.9757, 1.1454] | yes | inf (g = 0) | 0.000 |
| 50021 | eta | 1386 | 1385 | 0 / 490 / 1242 | 743 / 642 | [0.9744, 1.7482] | no | 0.0228 / 643 | 0.110 |
| 50021 | triv | 223 | 222 | 0 / 24 / 130 | 126 / 96 | [0.7170, 1.1598] | no | 0.00132 / 37.7 | 0.686 |
| 50021 | triv | 463 | 462 | 0 / 72 / 366 | 254 / 208 | [0.7170, 1.1909] | no | 0.00331 / 18.4 | 0.718 |
| 50021 | triv | 1386 | 1385 | 0 / 652 / 1293 | 816 / 569 | [0.7170, 1.2767] | no | 0.00388 / 90.5 | 0.692 |

Truncated Dirichlet polynomial P(s) = sum_{n <= sqrt p} c_n n^-s:

| p | row | M | zeros in [-3,3]x(0,40] | in 0<Re s<2 | Re range | dist. of Sp zeros to nearest P zero: min / median / max |
|---|---|---|---|---|---|---|
| 5003 | eta | 70 | 26 | 21 | [-2.383, 0.623] | 0.081 / 0.433 / 1.014 |
| 5003 | triv | 70 | 26 | 25 | [-1.401, 0.970] | 0.078 / 0.516 / 1.244 |
| 20021 | eta | 141 | 31 | 26 | [-1.506, 0.658] | 0.054 / 0.311 / 0.670 |
| 20021 | triv | 141 | 29 | 27 | [-0.475, 1.031] | 0.115 / 0.482 / 1.183 |
| 50021 | eta | 223 | 34 | 28 | [-1.478, 0.682] | 0.052 / 0.292 / 0.709 |
| 50021 | triv | 223 | 34 | 29 | [-2.051, 1.044] | 0.064 / 0.464 / 1.272 |
