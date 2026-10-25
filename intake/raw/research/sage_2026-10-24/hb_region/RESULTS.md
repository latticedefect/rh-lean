# hb_region: the domination region of the η row's Fricke pair (2026-10-24 night)

Question (LIVE_PROOF.md §7.5 "Step 2 measured", §7.9 "THE OPEN INPUT"; Lean `Bridge/BrandtProbe/HermiteBiehler.lean`,
`HBDominant L θ := ∀ s, θ < Re s → ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖`): where is
r(s) = ‖Λ_D(s)‖/‖Λ_S(s)‖ < 1, for the η row (D = −108) at p = 5003, 20021, 50021? Scripts and rerun commands: `README.md`;
all tables: `tables.md` (`hb_tables.py`). Every number names its script and log.

**Caveats, binding on every statement.** Three levels only. Heights 0 < t ≤ 40, where GRH for L(η) is already
numerically verified. Grid 0.01 in σ, 0.05 in t (line Re s = 1: 0.001 in t); σ ≤ 3 for "all σ' ≥ σ". float64
evaluation, relative accuracy ≈ 1e−11 (gates below). The trend in p is three points.

## 0. Objects, gates

* Λ_S = completed function with S main and D dual, Λ_D = with D main and S dual. In Lean's convention
  `completed S D = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`; with D as stored in `rows_<p>.npz` (Fricke sign +,
  `../forward_zeros/RESULTS.md`) Lean's `completed D S` is −Λ_D, the same modulus, so r is the ratio in `HBDominant`.
* Evaluation (`hb_grid.sage`, `hbgrid_<p>.log`): `fz_common.QR` (split Mellin integral with complex split point A e^{iα}).
  Λ_S on the row as stored with A = 1, σ ∈ [−1, 3]; Λ_D on the swapped row (S ↔ D) with A = 1.3, σ ∈ [0.5, 3]: two
  independent quadratures. t = 0.05k, k = 1..800.
* **Gate Λ_S(s) = Λ_D(2 − s)** (`hbgrid_<p>.log`, "GATE"):
  * whole overlap σ ∈ [−1, 1.5] × t ∈ (0, 40] (200800 points, as Λ_S(σ + it) = conj Λ_D(2 − σ + it)): η max relative
    deviation 9.1e−11, 4.3e−11, 7.2e−11 (5003, 20021, 50021); 3.3e−11, 1.7e−11, 2.4e−11 at distance > 0.02 from every
    zero of Λ_S; 99.9% quantile ≤ 7.2e−12. triv: 1.6e−10, 3.2e−11, 2.1e−10 overall (points next to zeros), ≤ 6.7e−12 away
    from zeros.
  * without conjugation, Λ_D(2 − s) at Im(2 − s) < 0 by mpmath's real-A incomplete-Γ split (`fz_common.lam_mp`) at 8 points
    (0.5+4.4i … 0.7+39.9i): η ≤ 4.5e−13, 1.7e−13, 9.3e−13; triv ≤ 3.8e−13, 1.6e−12, and 1.2e−10 at 1.0+33.3i at 50021,
    which is 2.4e−4 from a zero of Λ_triv (relative error inflated by |Λ| ≈ 0).
  * α-independence on the 7 band-boundary rows: ≤ 1.7e−12 (η), ≤ 1.7e−11 (triv).
  * **The 1e−10 gate passes for η at every level** (away from zeros, and at all mpmath points). For triv it passes
    except the one point next to a zero.
* Front (`hb_analyze.py`, `hb.log`): |F_p − L(η)| < 1e−6, F_p = Λ_S/(Γ(s)(√p/2π)^s)/6, L(η) by PARI (`hb_leta.sage`).
  Heights on σ = ½: **empty, 3.10, 9.70** (1e−3 front: 2.05, 8.85, 16.25). |F − L| at 0.55 + 0.05i: 6.85e−5, 1.27e−8,
  1.83e−12. These reproduce `../forward_zeros/RESULTS.md` (3.11, 9.71 on its 0.1 grid; 6.8e−5, 1.3e−8, 1.8e−12).

## 1. r on the grid, and σ_HB(p; T) (`hb_analyze.py`, `hb.log`, `tables.md` A–D)

**Exact identity, measured.** The coefficients are real, so Λ_X(s̄) = conj Λ_X(s). With Λ_D(s) = Λ_S(2 − s) this gives
**r(2 − s̄) = 1/r(s)**, and **r = 1 on Re s = 1** (Λ_S(1 + it) = conj Λ_D(1 + it), as in `../forward_zeros`). Measured:
max |r − 1| on Re s = 1 over t ≤ 40: **1.0e−12, 1.1e−12, 1.5e−12**. min r over σ ∈ [0.50, 0.99]: 1.0466, 1.0612, 1.0709
= 1/(max r at σ = 1.01).

Per σ, max_t r (t ≤ 40) / inside the 1e−6 front / above it (full table B in `tables.md`, all σ = 0.50..1.20):

| σ | 5003: all / front / above | 20021: all / front / above | 50021: all / front / above |
|---|---|---|---|
| 0.50 | 4044 / – / 4044 | 7830 / 944 / 7830 | 5.23e4 / 1.21e4 / 5.23e4 |
| 0.55 | 2987 / – / 2987 | 2.33e4 / 264 / 2.33e4 | 6570 / 838 / 6570 |
| 0.60 | 2370 / – / 2370 | 1380 / 98.5 / 1380 | 1720 / 271 / 1720 |
| 0.70 | 671 / – / 671 | 496 / 24.5 / 496 | 139 / 52.7 / 139 |
| 0.80 | 23.8 / – / 23.8 | 30.3 / 7.83 / 30.3 | 24.8 / 13.2 / 24.8 |
| 0.90 | 4.31 / – / 4.31 | 5.03 / 2.85 / 5.03 | 4.90 / 3.58 / 4.90 |
| 0.95 | 2.06 / – / 2.06 | 2.23 / 1.69 / 2.23 | 2.21 / 1.92 / 2.21 |
| 0.99 | 1.154 / – / 1.154 | 1.173 / 1.110 / 1.173 | 1.172 / 1.141 / 1.172 |
| 1.00 | 1 / – / 1 | 1 / 1 / 1 | 1 / 1 / 1 |
| 1.01 | 0.9555 / – / 0.9555 | 0.9423 / 0.9423 / 0.9196 | 0.9338 / 0.9338 / 0.8950 |
| 1.05 | 0.7965 / – / 0.7965 | 0.7431 / 0.7431 / 0.6579 | 0.7099 / 0.7099 / 0.5744 |
| 1.10 | 0.6344 / – / 0.6344 | 0.5522 / 0.5522 / 0.4332 | 0.5039 / 0.5039 / 0.3306 |
| 1.20 | 0.4025 / – / 0.4025 | 0.3050 / 0.3050 / 0.1659 | 0.2540 / 0.2540 / 0.1110 |

On σ ∈ [0.50, 0.99], **min_t r > 1** at every σ and level (smallest value 1.047 at σ = 0.99, 5003); the large maxima
are the zeros of Λ_S (§2). For σ > 1 the maximum over t sits at the lowest grid height t = 0.05. Further right
(table D): max_t r at σ = 1.5 / 2 / 3: 0.103 / 0.0109 / 1.4e−4 (5003), 0.052 / 0.0027 / 8.6e−6 (20021),
0.033 / 0.0011 / 1.4e−6 (50021).

**σ_HB(p; T)** (smallest grid σ with r < 1 − 1e−9 at every grid point σ' ∈ [σ, 3], t ≤ T):

| p | T = front (1e−6) | T = front (1e−3) | T = 10 | T = 20 | T = 40 |
|---|---|---|---|---|---|
| 5003 | n/a (front empty) | 1.01 (T = 2.05) | 1.01 | 1.01 | 1.01 |
| 20021 | 1.01 (T = 3.10) | 1.01 (T = 8.85) | 1.01 | 1.01 | 1.01 |
| 50021 | 1.01 (T = 9.70) | 1.01 (T = 16.25) | 1.01 | 1.01 | 1.01 |

On the grid σ = 1.00 is excluded only because r = 1 there. **Refinement at the crossing**: since log r(1 + δ + it) =
−2δ Re(Λ_S'/Λ_S)(1 + it) + O(δ³), r < 1 just right of the line iff Re(Λ_S'/Λ_S)(1 + it) > 0. Measured on t = 0.001k,
k ≤ 40000 (`hb.log`): **min = 2.2756, 2.9689, 3.4267**, attained at the lowest point t = 0.001 (max 7.2, 8.0, 7.9).
Direct evaluation at δ = 1e−3 (Λ_S at σ = 1 ± 0.001 on the same fine t grid): max_t r(1.001 + it) = **0.995459, 0.994080,
0.993170**, agreeing with the first-order formula to 2.7e−8; at δ = 0.01 the formula matches the grid to 2.6e−5. So
**σ_HB(p; T) = 1 for every p and every T ∈ {front, 10, 20, 40}**, with domination on all of Re s > 1 in the box.
The minimum of the line criterion is log(√p/2π) + ψ(1) + Re L'/L(η, 1 + 0.001i) to 1.0e−4, 1.2e−6, 1.2e−6
(L'/L(η, 1 + 0.001i) = 0.4316866 − 0.00095i, PARI, `README.md`): it grows as ½ log p (increments 0.6933, 0.4578 against
½ log(20021/5003) = 0.6934, ½ log(50021/20021) = 0.4578).

## 2. The r = 1 contour and the zeros (`hb.log`, `tables.md` E)

* **Contour.** On [0.50, 3.00] × (0, 40], the grid points with |log r| < 1e−8 are exactly the 800 points of σ = 1.00
  at every level; there is no sign change of log r between grid neighbours anywhere else (0 in the σ direction, 0 in
  the t direction). Sign of log r: + on every grid point with σ < 1, − on every one with σ > 1. **The only r = 1 curve
  in the box is the line Re s = 1**, at all three levels, inside and above the front.
* **Zeros.** r = ∞ at the zeros of Λ_S: the grid maxima within 0.03 of them are 2.4e2 to 1.7e4 (e.g. 50021:
  0.500 + 2.82i: 1.5e3, 0.500 + 15.00i: 1.7e4). r = 0 at the zeros of Λ_D, 2 − ρ̄: grid minima within 0.03 of them
  1e−3 to 5e−5 (50021: 1.500 + 2.82i: 6.7e−4, 1.500 + 15.00i: 6.0e−5). All zeros of Λ_S in the box have Re ρ ≤ 0.716,
  0.687, 0.584 (`../forward_zeros`), all zeros of Λ_D Re ≥ 1.284, 1.313, 1.416; each lies on the side of the line
  where r already has that sign, so neither produces an r = 1 curve.
* **The equivalence for the Fricke pair.** r < 1 on Re s > σ holds for σ = 1 (no zero of Λ_S on Re s ≥ 1 in the box,
  and r < 1 on Re s > 1): the Hermite–Biehler equivalence holds there. For σ < 1 it fails at every level regardless
  of the zeros: all zeros lie in Re s ≤ 0.716 / 0.687 / 0.584, yet r ≥ 1.047 on (0.716, 1) / (0.687, 1) / (0.584, 1)
  (from r(2 − s̄) = 1/r(s)). **Inside the front the crossing does not move with p: it is Re s = 1 at 20021 and at
  50021** (and at 5003 on the 1e−3 front).
* **Supplementary: shifted pairs** (not the pair `HBDominant` uses). R_c(s) = |Λ_S(2c − s̄)|/|Λ_S(s)| on
  c < Re s ≤ min(3, 2c + 1); R_1 = r. σ*(p; T) = smallest c (step 0.01) with R_{c'} < 1 for every c' ≥ c, against the
  largest Re ρ among zeros of Λ_S with Im ρ ≤ T:

| p | T | σ*(p; T) | max Re ρ (Im ρ ≤ T) |
|---|---|---|---|
| 5003 | 10 / 20 / 40 | 0.56 / 0.71 / 0.72 | 0.5603 / 0.7040 / 0.7160 |
| 20021 | front 3.10 / 10 / 20 / 40 | 0.50 / 0.50 / 0.58 / 0.69 | 0.49999980 / 0.50032 / 0.5766 / 0.6865 |
| 50021 | front 9.70 / 10 / 20 / 40 | 0.50 / 0.50 / 0.51 / 0.59 | 0.50000005 / 0.50000021 / 0.5027 / 0.5843 |

  σ* and max Re ρ agree to the 0.01 grid step in every case (the grid cannot resolve zeros 5e−8 right of c = ½; at
  50021 a zero lies at Re ρ = 0.50000005, so R_½ is strictly unbounded there although the grid shows < 1). Inside the
  front max R_½ = 0.9491 (20021), 0.9405 (50021) (on the 1e−3 front at 5003: 0.9624), equal to (p/108)^{−0.01} =
  0.949, 0.940, 0.962 at σ = 0.51 (the front model, §3). Trivial row: σ*(40) = 1.01 at every level, R_1 ≡ 1,
  max Re ρ = 1 (all its zeros are on Re s = 1).

## 3. Trend in p (`hb.log`, `tables.md` A, F)

* σ_HB(p; front) = σ_HB(p; 40) = 1 at every level (§1). Log-log fits of σ_HB, or of σ_HB − ½ = ½, against p or against
  the front height (2.05 / 3.10 / 9.70 / 16.25) have slope exactly 0. **The domination region of the Fricke pair inside
  the front does not approach Re s > ½; it is Re s > 1 at every level.**
* r at σ = ½ + 0.05 inside the front (table F): min / median / max over the 1e−6 front: 20021 14.4 / 17.8 / 264
  (66 points, t ≤ 3.30); 50021 21.8 / 83.5 / 838 (199 points, t ≤ 9.95); 5003 (1e−3 front, t ≤ 2.15): 7.73 / 8.26 / 13.0.
  At fixed t: r(0.55 + 0.5i) = 7.82, 14.59, 22.04; r(0.55 + 2i) = 11.38, 21.24, 32.08. **r moves away from 1, upward**,
  log-log slope in p 0.450 (t = 0.5, 1, 2), 0.452 (t = 3), 0.456 (t = 5); at σ = 0.60: 0.400; at σ = 0.75: 0.250.
* Front model: inside the front Λ_S(s) ≈ 6(p/108)^{s/2}Λ_η(s) with Λ_η the completed L(η), so
  r(σ + it) ≈ (p/108)^{1−σ}|Λ_η(2 − σ + it)/Λ_η(σ + it)|. Measured r against it: max relative deviation 3.3e−6, 3.5e−6
  (σ = 0.55, 1e−6 front, 20021, 50021), 3.4e−4 (5003, 1e−3 front); slopes 1 − σ = 0.45, 0.40, 0.25 as measured. Above
  the front the fixed-t slopes are not converged (t = 10, 20, 40 at σ = 0.55: 0.37, 0.29, 0.54; pairwise 0.33 → 0.45,
  0.15 → 0.53, 0.36 → 0.86).

## 4. Control: the trivial row with its photon removed (`hb_tables.py`, `tables.md` G; `hbgrid_<p>.log`)

D = S for this row, so Λ_D ≡ Λ_S as functions and r ≡ 1 on the whole plane, not only on Re s = 1. Measured with the
two independent quadratures (A = 1 vs A = 1.3) on [0.5, 3] × (0, 40]: max |r − 1| = 9.6e−11, 3.2e−11, 1.6e−10 (at
points next to its zeros, which lie on σ = 1), 5.3e−12, 3.9e−12, 4.0e−12 at distance > 0.02 from every zero;
on σ < 1: ≤ 7.4e−12; on σ > 1: ≤ 6.1e−12; on Re s = 1: 9.6e−11, 3.2e−11, 1.6e−10. σ_HB does not exist (r is never
< 1 − 1e−9). Re(Λ'/Λ)(1 + it) = 0 on the line (Λ real there). Shifted pairs: σ* = 1.01 on the grid at every level
(max R_c at c = 1.10: 0.993, 0.991, 0.989; at c < 1: 1.6e3 to 9.0e5, the zeros on Re s = 1).

## 5. Reading (numbers only)

For the η row's Fricke pair at p = 5003, 20021, 50021, r = ‖Λ_D‖/‖Λ_S‖ equals 1 on Re s = 1 to ≤ 1.5e−12 and
satisfies r(2 − s̄) = 1/r(s) (real coefficients, Λ_D(s) = Λ_S(2 − s), gate ≤ 9.1e−11); the only r = 1 curve in
[0.5, 3] × (0, 40] is Re s = 1; r < 1 on all of 1 < Re s ≤ 3 (max 0.956, 0.942, 0.934 at σ = 1.01; line criterion
min Re(Λ_S'/Λ_S)(1 + it) = 2.28, 2.97, 3.43 > 0, growing as ½ log p) and r > 1 on all of 0.5 ≤ Re s < 1 (min 1.047,
1.061, 1.071). Hence σ_HB(p; T) = 1 for every level and every T ∈ {front, 10, 20, 40}, with zero slope in p and in the
front height. Inside the front r(0.55 + it) is 7.7–13 (5003, 1e−3 front), 14–264 (20021), 22–838 (50021), growing as
p^{0.45} = (p/108)^{1−σ}, matching the front model to 3.5e−6. The domination hypothesis `HBDominant L θ` of
`HermiteBiehler.lean` therefore fails for every θ < 1 at all three levels (it fails on Re s = 1 itself, where the two
moduli are equal), and holds for θ = 1 in the box. The Hermite–Biehler equivalence "dominated right of c iff all zeros
of Λ_S lie in Re s ≤ c" holds, at the 0.01 grid step, for the shifted pairs R_c (reflection about Re s = c): σ*(p; 40) =
0.72, 0.69, 0.59 against max Re ρ = 0.716, 0.687, 0.584, and σ* = 0.50 inside the front against zeros at ½ ± 2e−7
(20021) and ½ + 5e−8 (50021). For the Fricke pair (c = 1) it holds only at c = 1. Control: the trivial row has r ≡ 1
to ≤ 1.6e−10 (D = S). Caveats: three levels; t ≤ 40, where GRH for L(η) is numerically known; σ ≤ 3; grid 0.01 × 0.05
(line 0.001); the shifted-pair abscissa cannot see zeros within 0.01 of c; trend slopes above the front not converged.
