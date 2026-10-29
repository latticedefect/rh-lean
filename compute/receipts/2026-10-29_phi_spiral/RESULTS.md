VERDICT: MIXED — Part 1 POS (on the integral golden lattice at 23, 67, 107, 167, 191, 199 every T_ℓ, ℓ ≤ 47, is a + b·T₂ with a, b ∈ ℤ, i.e. multiplication by a_ℓ ∈ ℤ[φ]; multiplier order = ℤ[φ], index 1; −T₂ is GL₂(ℤ)-conjugate to [[1,1],[1,0]] at all six, explicit bases given); Part 2 NEG (ε = −1 at 107, 167, 191, rank 1; ε = +1 at 23, 67, 199, rank 0 — the thesis's numbers reproduced to 6 digits; no registered residue feature separates the two groups except p mod 120, which separates only because the six residues are all distinct); Part 3 NEG (unit norm vs ε over the 15 quadratic orbits ≤ 199: 14 of 15 fields have a unit of norm −1, Fisher p = 1.00; field = ℚ(√5) vs ε = −1: p = 0.077).

Proposal: `proposal.md` (11:26 EDT, commit 3da10f4, before any computation), addendum "prior record" (11:28 EDT, commit 8bc17bf,
before any computation) after Tom's "I'm pretty sure I've done this in the thesis before". Every number is in `data/part{1,2,3}.json`
and `tables.md`. Conventions: w_p = Atkin–Lehner eigenvalue, a_p = −w_p (checked at every orbit), ε = −w_p; in the Brandt module
B(p) acts on the golden block as a_p·I = ε·I.

## What is the thesis's (reproduced) and what is new
- **Thesis, reproduced here:** the strict golden levels ≤ 200 are exactly 23, 67, 107, 167, 191, 199 (129/134b/193); the signs
  (138/144/154/334): B(p) = −1 on the golden block ("Fricke −1") at 107, 167, 191, = +1 at 23, 67, 199; w_p, ε, L(f, 1), L′(f, 1)
  at the six levels (334: all 24 numbers agree to the 6 printed digits); T_q = a_q I + b_q T₂ for q ∈ {3, 5, 7, 11} (364: all 24
  affine pairs reproduced); a_q at 167 for q ≤ 47 (332: the a_ℓ column for 167 agrees, e.g. a₄₁ = 5 − 8φ); P-154b's outcome (the
  only sign-pure class mod 4, 5, 8, 20 on the 28 golden primes ≤ 3600 is 11 mod 20: 191, 251, 1811, 1831, all ε = −1).
- **New here:** the ℤ^H-saturated lattice L and T_ℓ on it for all ℓ ≤ 47 (integral, affine in T₂ with integer coefficients),
  the order computation, the explicit Fibonacci bases; the W-split dimensions of S₂(Γ₀(p)); the registered features mod 12, mod 120,
  ±1 mod 5 on the six and on 154's 28-prime sequence (sign-pure classes mod 12, 24, 60, 120 and by (5/p)); all of Part 3 (no unit-norm
  census against ε was found in the thesis tree).

## Part 1 — POS (real multiplication by ℤ[φ], explicit)
At each level dim V = 2 (V = ker(B₂² + B₂ − I)); L = V ∩ ℤ^H (saturated, LLL). On L:
- T₂ = [[0,−1],[−1,−1]] (23, 107, 167), [[−1,1],[1,0]] (67, 199), [[0,1],[1,−1]] (191); charpoly x² + x − 1 at all six.
- Every T_ℓ (ℓ ≤ 47, ℓ ≠ p; 14 or 15 primes per level, 89 matrices) is integral and equals a·I + b·T₂ with a, b ∈ ℤ; its charpoly is
  (x − a_ℓ)(x − a_ℓ′). With a₂ = φ − 1 = 1/φ, a_ℓ = (a − b) + bφ (table in tables.md; e.g. at 167: a₃ = −φ, a₅ = −1, a₇ = −3 + φ,
  a₁₁ = 0, a₁₉ = −2 + 4φ, a₄₁ = 5 − 8φ, a₄₇ = 7).
- Multiplier ring O(L) = centraliser of T₂ in M₂(ℤ): [O(L) : ℤ[T₂]] = 1, disc ℤ[T₂] = 5, so O(L) = ℤ[T₂] ≅ ℤ[φ] (conductor 1);
  the ℤ-span of {I, T_ℓ} is all of O(L) (index 1; T₂ alone generates). B(p) acts as +I (23, 67, 199) or −I (107, 167, 191).
- Fibonacci: P⁻¹(−T₂)P = [[1,1],[1,0]] with P = [[2,−3],[−1,2]] (23, 107, 167), [[−5,−3],[3,2]] (67, 199), [[2,−3],[1,−2]] (191);
  the corresponding basis vectors in ℤ^H (Brandt class coordinates) are in tables.md (e.g. 167: (0,0,0,0,2,0,−2,−1,1,0,…),
  (0,0,0,0,−3,0,3,2,−2,0,…)). So T₂ = −F, F the Fibonacci matrix, in a lattice basis at every level; T₂ⁿ = (−1)ⁿ[[F_{n+1}, F_n],
  [F_n, F_{n−1}]] there. Expected a priori (Shimura; ℤ[φ] is maximal of class number 1, Latimer–MacDuffee); the content is the
  explicit matrices and the integer coefficients.

## Part 2 — NEG for a residue separation; the signs and ranks reproduced
| p | w_p | ε | B(p) on L | order at s = 1 (both conjugates) | L(f,1) | L′(f,1) | dim w=+1 / w=−1 in S₂(Γ₀(p)) |
|---|---|---|---|---|---|---|---|
| 23 | −1 | +1 | +I | 0, 0 | 0.450379, 0.551606 | — | 0 / 2 |
| 67 | −1 | +1 | +I | 0, 0 | 0.594811, 1.130847 | — | 2 / 3 |
| 107 | +1 | −1 | −I | 1, 1 | 0, 0 | 0.633706, 0.843263 | 2 / 7 |
| 167 | +1 | −1 | −I | 1, 1 | 0, 0 | 0.819642, 1.116701 | 2 / 12 |
| 191 | +1 | −1 | −I | 1, 1 | 0, 0 | 0.781588, 1.227733 | 2 / 14 |
| 199 | −1 | +1 | +I | 0, 0 | 1.080266, 1.895326 | — | 4 / 12 |
(conjugates ordered a₂ = −φ, 1/φ.) The record's "Fricke-odd at 107, 167, 191" is true in the Brandt convention (B(p) = −1) and
means ε = −1, odd (here: 1) analytic rank, w_p = +1; in the Atkin–Lehner convention those three are W_p = +1. At 107, 167, 191 the
whole w_p = +1 part of S₂ is 2-dimensional, i.e. it is exactly the golden pair; at 23 it is 0, at 67 it is the −φ² orbit, at 199 a
quartic orbit containing ℚ(√5) (disc 725).
Registered features on the six (ε = −1 group {107, 167, 191} vs ε = +1 group {23, 67, 199}): p mod 5 {2, 2, 1} vs {3, 2, 4}; mod 8
{3, 7, 7} vs {7, 3, 7}; mod 12 {11, 11, 11} vs {11, 7, 7}; mod 120 {107, 47, 71} vs {23, 67, 79}; (5/p) = (p/5) {−1, −1, +1} vs
{−1, −1, +1}; ±1 mod 5 {no, no, yes} vs {no, no, yes}. Only mod 120 separates, and only because all six residues differ (any
modulus with six distinct residues separates trivially). Suggestive at most, not established, with 6 levels.
Extension on the thesis's 28 golden primes ≤ 3600 (154's signs, 16 × ε = −1, 12 × +1): no sign-pure class mod 4, 5, 8, 12 or by
(5/p); mod 20 one pure class (11: 4 primes, all −1 — the thesis's P-154b result), mod 24 one (11: 3, −1), mod 60 six classes of 2–3
members, mod 120 four classes of 2. The all-ε = −1 pattern mod 12 on the six (11 mod 12) does not persist (mod 12 has no pure class
on 28). A fixed class of 4 drawn from this sequence is all −1 with probability C(16,4)/C(28,4) = 0.089 (one of 8 classes mod 20).

## Part 3 — NEG (no association; little power)
41 prime levels 11 … 199 (13 has no newforms), 86 orbits: 22 of degree 1, 15 of degree 2, 49 of degree ≥ 3. Quadratic fields:
ℚ(√5) × 11 (levels 23, 31, 67 (two), 73, 103, 107, 167, 191, 193, 199), ℚ(√2) × 2 (29, 43), ℚ(√13) × 1 (73), ℚ(√3) × 1 (113).
Fundamental units φ⁻¹-type (1 − √5)/2, 1 + √2, (3 − √13)/2 have norm −1; 2 + √3 (113) has norm +1: 14 "Möbius twist", 1 "cylinder".
- N(u) = −1 vs ε = −1: [[7, 7], [0, 1]] (rows N(u) = −1 / +1, columns ε = −1 / +1), Fisher two-sided p = 1.00. Same with w_p: p = 1.00.
- K = ℚ(√5) vs ε = −1: [[7, 4], [0, 4]], p = 0.077. All 7 quadratic orbits with ε = −1 have K = ℚ(√5) (a₂ = −φ at 107, 167, 191;
  a₂ = −φ² at 67, 73, 103, 193); the 4 ℚ(√5) orbits with ε = +1 are 23, 31 (a₂ = φ), 67, 199.
- Post hoc (labelled): strict golden vs ε = −1: [[3, 3], [4, 5]], p = 1.00.
- Golden levels: strict (a₂ minpoly x² + x − 1) ≤ 199 = {23, 67, 107, 167, 191, 199}, exactly the record's list. Orbit field ⊇ ℚ(√5):
  {23, 31, 67, 73, 103, 107, 137, 167, 173, 191, 193, 199} (137, 173, 199 through a quartic field of discriminant 725).
- Fields of degree ≥ 3 by sign: ε = −1 orbits (w_p = +1) have discriminants 49 (cubic ℚ(ζ₇)⁺, × 7), 81 (× 1), 725 (× 3),
  24217 (× 3), 65657, 70601; every ε = +1 orbit of degree ≥ 3 has a different field (148 × 3, 257 × 3, 321, and 30 others, one each,
  degrees 4–14). No field occurs in both sign classes except ℚ(√5).
Controls: none beyond the tables (registered). Counts as stated.
