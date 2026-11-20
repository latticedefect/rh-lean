# one_type: quick test (scratch, no receipt, not on the record)

`/usr/bin/python3 one_type.py 10000000 123 > one_type.out` (pure Python; numpy, mpmath and sympy are missing; L'/L(1, chi) from PARI/gp 30 digits, `/opt/homebrew/bin/gp`). Λ over all prime powers ≤ 10^7 (665134). Run time 14 s. Definitions as in `ForcedSums.lean` (a = x, b = 1; Counts: σ ∉ Φ and σ ≠ −1; Φ* = {1} ∪ {−g : g ∈ Φ, g ≠ 1}). Grids are integer x; Riesz sums are exact at those points (double precision).

## T1, fixed l (x from 10^3 to 10^7, 8 points per decade)

Identity (a): max |W − ½(Sz − R) − ½D| over all 17 types and 33 x = 1.5e-8 (rounding). R ≥ 0 at every point; max R/bound = 0.065 (at x = 10^3), 0.039 at x = 10^7.

κ_L = −Σ_{ψ odd} d̂(ψ)(L'/L)(1,ψ); κ_part = Σ_{n ≤ 10^7} Λ(n)d(n)/n. E = D − κ_L x. Random types are distinct from each other and from half/QR (l = 7 has only 4 types: all four are here).

| l | type | κ_L | D(10^7)/10^7 | κ_part − κ_L | E/√x range, x ∈ [10^4, 10^7] |
|---|---|---|---|---|---|
| 7 | half {1,2,3} | −0.2822494 | −0.282222 | −5.1e-6 | −0.17 .. 0.22 |
| 7 | QR {1,2,4} | −0.0278435 | −0.027857 | −1.7e-4 | −0.20 .. 0.14 |
| 7 | {1,3,5} | 0.0278435 | 0.027857 | 1.7e-4 | −0.14 .. 0.20 |
| 7 | {1,4,5} | 0.2822494 | 0.282222 | 5.1e-6 | −0.22 .. 0.17 |
| 11 | half | −0.6303118 | −0.630144 | 5.1e-5 | −0.68 .. 0.62 |
| 11 | QR | −0.0348887 | −0.034785 | 2.1e-4 | −0.45 .. 0.33 |
| 11 | rand1 | 0.3503487 | 0.350269 | 9.7e-5 | −0.31 .. 0.42 |
| 11 | rand2 | 0.2450744 | 0.245090 | 6.5e-5 | −0.27 .. 0.27 |
| 11 | rand3 | 0.3961662 | 0.396175 | 3.5e-5 | −0.66 .. 0.58 |
| 13 | half | −0.7970868 | −0.796965 | 1.2e-4 | −0.61 .. 0.73 |
| 13 | rand0 | −0.1244731 | −0.124281 | −2.0e-4 | −0.51 .. 0.64 |
| 13 | rand1 | 0.1244731 | 0.124281 | 2.0e-4 | −0.64 .. 0.51 |
| 13 | rand2 | 0.4034723 | 0.403488 | 3.2e-4 | −0.41 .. 0.52 |
| 101 | half | −2.8804470 | −2.880466 | −1.3e-6 | −0.52 .. 0.77 |
| 101 | rand0 | 0.8011511 | 0.801151 | 2.3e-4 | −1.55 .. 2.34 |
| 101 | rand1 | −0.3486195 | −0.349649 | −5.6e-4 | −3.26 .. −0.68 (one-signed) |
| 101 | rand2 | −0.1295537 | −0.130073 | −1.0e-4 | −7.18 .. −1.64 (one-signed; |E|/√x falls from 7.2 at 2.4e4 to 1.6 at 10^7) |

κ_L is real (imaginary part ≤ 1.3e-14). Types Φ and Φ' with d' = −d give κ' = −κ (l = 7, 13 rows), as oddness requires.

## T2, fixed host (x from 10^3 to 10^7, 4 points per decade)

Hypotheses used: `HostPrimes q` = `Hyp3 q` (q_i prime, q_i ≡ 3 mod 4, distinct) and jacobiSym(q0,q1) = jacobiSym(q1,q2) = jacobiSym(q2,q0) = 1, from `Formalism/CMTypeGalois/StatementGroup.lean` (read as text). Smallest ordered triple (least max, then least sum): q = (3, 11, 7). Note `HostMu` also asks q_i ≠ 3, which this triple fails; so the run was repeated on their `NonVac` triple (7, 31, 11), which satisfies HostPrimes and q_i > 3.

Frobenius weight: Frob(p^k) = (jacobiSym(p, q_i)^k)_i, weight [s ∉ Φ] + [s ∉ Φ*] for one CM type Φ on (±1)^3 with 1 ∈ Φ; checked equal to 1 − ¼Σ_{S odd}χ_S(s) on all 8 types × 8 classes. Kronecker weight 1 − ¼Σ_S (D_S/n), D_S = ∏_{i∈S}(−q_i). Pair sum P = Σ over n coprime to q of Λ(n)(x/n − 1)·weight. Alt = Sz − ¼Σ_S S_χS (over all n).

| quantity | q = (3,11,7) | q = (7,31,11) |
|---|---|---|
| L'/L(1,χ_S), S = {0},{1},{2},{0,1,2} | 0.36828, −0.08422, 0.01564, −0.98254 | 0.01564, −0.45116, −0.08422, 0.01412 |
| max |w_Frob − w_Kron|, n ≤ 10^7 | 0 | 0 |
| P(Frob) = P(Kron) at 10^7 | 1.3355778e8 (equal) | 1.3767899e8 (equal) |
| predicted coeff of Alt: −(1+γ) + ¼ΣL'/L | −1.7479265 | −1.7036215 |
| fitted coeff of Alt − x log x (LSQ, x ≥ 10^4) | −1.7478338 (diff 9.3e-5) | −1.7037188 (diff −9.7e-5) |
| ramified correction (n = q_i^k dropped), computed | −1.0144896 | −0.6465245 |
| predicted coeff of P = above + correction | −2.7624161 | −2.3501459 |
| fitted coeff of P − x log x | −2.7623222 (diff 9.4e-5) | −2.3502421 (diff −9.6e-5) |
| (P − x log x − c_pred x)/√x, range x ≥ 10^4 | −0.22 .. 0.41 | −1.25 .. 0.59 |
| (Alt − x log x − c_pred x)/√x, range x ≥ 10^4 | −0.27 .. 0.31 | −1.31 .. 0.39 |
| (S_χ + x L'/L(1,χ))/√x, max abs over the 4 χ, x ≥ 10^4 | 1.18 (D = −231) | 4.73 (D = −2387) |

The pair sum over n coprime to the q_i is not Sz − ¼ΣS_χS: they differ by a linear term (−1.014x and −0.647x), the ramified prime powers. With that term added, the fit matches to 1e-4.

## T3, growing l (Gz/√x = 0.0175, 0.0116, 0.0110, 0.0088 at x = 10^4 .. 10^7)

l1 = next prime after √x, l2 = next prime after √x·log²x. t_g = A_g − A_{−g}; D(Φ) = Σ over pairs ±t_g (sign −1 iff g ∈ Φ).

| x | l | R | R bound | D/x: half, r0, r1, r2 | D/√x: half, r0, r1, r2 | t_2/x, t_3/x, t_5/x | Σ|t_g|/x | min |D|/√x greedy | min |D|/√x KK |
|---|---|---|---|---|---|---|---|---|---|
| 1e4 | 101 | 888.6 | 28394 | −2.89, −1.57, −0.48, −0.98 | −289, −157, −48, −98 | 0.38, 0.34, 0.30 | 4.21 | 0.167 | 2.4e-6 |
| 1e4 | 8501 | 1.60 | 342.5 | −7.10, −0.45, −0.80, 0.31 | −710, −45, −80, 31 | 0.35, 0.37, 0.32 | 7.63 | 1.8e-4 | < float |
| 1e5 | 317 | 3778 | 138157 | −4.04, −0.16, −0.83, −0.13 | −1279, −51, −263, −41 | 0.35, 0.36, 0.32 | 5.69 | 0.051 | 1.4e-7 |
| 1e5 | 41927 | 14.7 | 1056 | −8.81, −1.43, 1.43, −0.36 | −2786, −451, 452, −115 | 0.35, 0.37, 0.32 | 9.86 | 2.3e-6 | < float |
| 1e6 | 1009 | 19926 | 615436 | −5.19, −0.16, −1.81, 0.33 | −5195, −163, −1807, 329 | 0.35, 0.36, 0.32 | 7.11 | 6.4e-3 | < float |
| 1e6 | 190871 | 51.5 | 3281 | −10.39, 0.21, −0.60, −0.72 | −10390, 209, −597, −718 | 0.35, 0.37, 0.32 | 12.0 | 6.4e-8 | < float |
| 1e7 | 3163 | 72114 | 2.64e6 | −6.34, 0.96, −1.08, 1.40 | −20040, 3034, −3426, 4414 | 0.35, 0.37, 0.32 | 8.41 | 1.3e-3 | < float |
| 1e7 | 821551 | 155.6 | 10241 | −11.88, −0.78, 1.81, 0.39 | −37556, −2476, 5727, 1235 | 0.35, 0.37, 0.32 | 13.98 | 5.5e-9 | < float |

"< float": Karmarkar–Karp result below double-precision resolution of the t_g (absolute error about 1e-10 × max|t|); exact value not decided by this run. The minimising type is chosen after x is fixed, separately at each x.

## Claims

- (a) holds: residual ≤ 1.5e-8 on every point (it is the identity W + W* = Sz − R, W − W* = D).
- (b) holds: D(x)/x → κ_L in every one of 17 types; κ_part(10^7) − κ_L between 1.3e-6 and 5.6e-4; D(10^7)/10^7 matches κ_L to the same order. κ ranges from −2.88 (l = 101 half) to 0.80; it is not 0, so one type's main term is ½(Sz main) + (κ/2)x.
- (c) holds with an l-dependent constant, not decided as an oscillation: |E|/√x ≤ 0.23 (l = 7), ≤ 0.69 (l = 11), ≤ 0.73 (l = 13), ≤ 7.2 (l = 101) on [10^4, 10^7]. For two l = 101 types E is one-signed over the whole range (−3.3 .. −0.7 and −7.2 .. −1.6), the second shrinking steadily in √x units; bounded by a few √x on this range, but a bias of that size is not ruled out.
- (d) holds for Sz − ¼ΣS_χS (fitted coefficient within 1e-4 of −(1+γ) + ¼ΣL'/L; oscillations of S_χ up to 4.7√x for D = −2387). Fails as worded for the pair sum over n coprime to the q_i: that sum is Sz − ¼ΣS_χS minus a linear ramified term (−1.014x for (3,11,7), −0.647x for (7,31,11)); with it the fit matches to 1e-4. Frobenius and Kronecker weights agree exactly at every prime power ≤ 10^7.
- (e) holds on this range: t_g/x ≈ 0.35, 0.37, 0.32 for g = 2, 3, 5 at both l rules; typical D/x between −11.9 (half) and 1.8 (random); greedy signs give |D| ≤ 0.17√x at l ≈ √x (1.3e-3√x at 10^7) and ≤ 1.8e-4√x at l ≈ √x log²x; Karmarkar–Karp goes below float resolution. Not tested: a single type that keeps |D| small over a range of x.
