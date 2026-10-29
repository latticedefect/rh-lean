# phi_spiral — proposal (written before any computation of this experiment; 2026-10-29, written 11:26 EDT)

Tom: "so the golden levels are showing you something" — "try it". Registered test of H90 (hints register,
`dag/plans/2026-10-26_hints_register.md`), plus the twist question and a census. No computation was run before this file.
Sage 10.9 (`/usr/local/bin/sage`, `sage -python`), PARI through Sage. Scripts `compute/sage/phi_spiral/`, outputs here.
Time cap ~25 min from 11:24 EDT; any single computation > 5 min ⇒ shrink (stated in RUN.md).

## Conventions (registered)
- Weight 2, prime level p, newform f. Atkin–Lehner (= Fricke) eigenvalue w_p: f | W_p = w_p f (Sage
  `atkin_lehner_eigenvalue`). For prime p ∥ N, a_p = −w_p. Root number of L(f, s): ε = −w_p. Analytic rank parity = (1 − ε)/2.
- In the Brandt module of level p, B(p) (the Frobenius involution on supersingular classes) has eigenvalue a_p = −w_p = ε on
  the cusp part. So "W = −1" in a Brandt-matrix convention (B(p) = −1) means w_p = +1, ε = −1, odd rank; in the
  Atkin–Lehner convention W_p = −1 means ε = +1. The record's claim "the golden pair is Fricke-odd at 107, 167, 191 and not at
  23, 67, 199" is checked in both conventions; RESULTS says which one makes it true.
- Golden level: a prime p for which some newform orbit has coefficient field containing ℚ(√5).

## Part 1 (H90's registered test)
At p ∈ {23, 67, 107, 167, 191, 199}: (a) the newform orbit(s) whose coefficient field K ⊇ ℚ(√5) (K recorded); (b) in
`BrandtModule(p)`, the Hecke-stable subspace V of that orbit (kernel of the minimal polynomial of a_2 on the cusp part, cut
further by T_3 if needed); L = V ∩ ℤ^H (saturation); T_ℓ (ℓ ≤ 50 prime, ℓ ≠ p) as integer matrices on L; for dim V = 2: check
charpoly(T_ℓ) = minpoly of a_ℓ over ℚ, record a_ℓ = x + yφ (φ = (1 + √5)/2, embedding fixed by a_2), the multiplier ring
O(L) = centraliser of T_2 in M_2(ℤ) and its conductor f in ℤ[φ], and the index of the ℤ-span of {I, T_ℓ} in O(L);
T₂ in a basis where it is ±[[1,1],[1,0]] if charpoly(T₂) = x² ∓ x − 1 (Latimer–MacDuffee: ℤ[φ] has class number 1, so every
such integer matrix is GL₂(ℤ)-conjugate to the Fibonacci matrix); otherwise say why not (charpoly differs).
Outcomes: POS = every T_ℓ integral on L, charpolys match, O(L) = ℤ[φ] (f = 1) or a recorded order, T₂ Fibonacci at every
level where a_2 ∈ {φ − 1 …}-type unit; NEG = some T_ℓ not acting as an element of a single quadratic order (would be a bug:
Shimura's real multiplication makes POS a theorem, so the content is the explicit matrices, f, and which levels have T₂
Fibonacci). MIXED = theorem holds but T₂ is Fibonacci only at some levels.

## Part 2 (the twist)
At each golden level, for the ℚ(√5) orbit: w_p, ε, a_p, analytic rank (PARI `lfunorderzero` on `lfunmf`) and L(f, 1) for each
conjugate (~6 digits); dim of the w_p = −1 and w_p = +1 parts of S₂(Γ₀(p)). Registered features to test for separating the
ε = −1 golden levels from the ε = +1 ones (all of them): p mod 5, p mod 8, p mod 12, p mod 120, (5/p), (p/5) (equal by
reciprocity), p ≡ ±1 mod 5. "Separates" = the two groups' value sets are disjoint. With 6 levels any separation is
suggestive, not established (with groups of 3 and 3, a random binary feature separates with probability 2/20 = 0.1).

## Part 3 (census, prime p ≤ 200; ≤ 150 if time)
Every weight-2 newform orbit of prime level p: degree; for degree 2: ℚ(√d), fundamental unit u, N(u) (−1 = "Möbius twist",
+1 = "cylinder"), w_p, ε; for degree ≥ 3: degree and field discriminant (polynomial discriminant if the maximal order is
slow), and whether K ⊇ ℚ(√5). Registered association tests over the quadratic orbits: N(u) = −1 vs ε = −1; N(u) = −1 vs
w_p = −1 (the same table with columns swapped); K = ℚ(√5) vs ε = −1. 2×2 tables, two-sided Fisher exact p-values
(scipy). Also: is the set of golden levels ≤ 200 exactly {23, 67, 107, 167, 191, 199}? Controls: none beyond the tables.
Meaning: a Fisher p < 0.05 would be a registered association worth a follow-up on more levels; p ≥ 0.05 is no evidence of
association at this sample size.

## Verdict format
One of POS / NEG / MIXED per part; RESULTS.md first line `VERDICT: …`.

## Addendum: prior record (2026-10-29, written 11:40 EDT, before any computation of this experiment)
Coordinator relay of Tom: "I'm pretty sure I've done this in the thesis before." Read (read-only) in
`intake/raw/thesis_rh/sage/` and `_out/`: 129, 138, 144, 149, 154, 193, 328, 330, 332, 334, 364, 365 (and greps for unit
censuses). What the thesis already established, and how this receipt changes because of it:
- **Definition.** The thesis's "golden" level is the strict one: x² + x − 1 | charpoly(B₂(p)) (a₂ ∈ {−φ, 1/φ}; 129, 134b,
  154). Golden primes ≤ 6000: 37 (193), the first six are 23, 67, 107, 167, 191, 199. The broader "a₂ ∈ ℚ(√5)" sector adds
  −φ² levels 73, 103, 193 (334, 330). This receipt keeps the proposal's broader K ⊇ ℚ(√5) in Part 3 and reports both lists.
- **Sign convention.** 144: a_p = −w_p at every orbit (the thesis writes w_p as "eps_p"); 138/149/154/334: the Brandt
  involution B(p) on the golden block is +1 at 23, 67, 199 and −1 at 107, 167, 191 ("Fricke −1"/"Fricke-odd" = B(p) = −1 =
  a_p = −1, i.e. w_p = +1, root number ε = −1). 334/332: newform w_p = −1, ε = +1, L(f,1) = 0.450/0.552 (23), 0.595/1.131 (67),
  1.080/1.895 (199); w_p = +1, ε = −1, L(f,1) = 0, L′(f,1) = 0.634/0.843 (107), 0.820/1.117 (167), 0.782/1.228 (191); zeros on
  the line to T = 30 by argument principle. So the record's "Fricke-odd at 107, 167, 191" is the Brandt convention (B(p) = −1),
  and is ε = −1 (odd analytic rank) in L-function terms.
- **Separation (Part 2's question).** 154 (28 golden primes ≤ 3600) registered P-154b "no class mod 4, 5, 8, 20 (≥ 2
  members) is sign-pure"; it came out **false**: in its mod tables the class 11 mod 20 has 4 members, all with Brandt sign
  −1 (ε = −1); every other class mod 4, 5, 8, 20 is mixed. 193's residue_report (37 golden ≤ 6000) records only golden vs all
  counts per class mod 4, 5, 8, 12, 20, 24 (no sign split). 154 also: sign sum −4 (bias to Brandt −1 persists), Dirichlet
  probes at s = 1/2, 1 not significant (shuffle percentiles 0.18, 0.32).
- **Part 1 partly done.** 364/365: on the golden block (kernel of B₂² + B₂ − I, a rational basis, not the ℤ^H-saturated
  lattice) T_q = a_q I + b_q T₂ with integer a_q, b_q for q ∈ {3, 5, 7, 11} at every 2-dimensional golden level < 1000
  (23 … 677); the block is Gram-self-adjoint; T_p = ±I; 251 has a 4-dim block whose swap does not extend to the quartic field.
  328 records a_q for q ≤ 47 at 167 (332's E_ap rows). Not in the thesis (as far as read): the integral lattice L = V ∩ ℤ^H
  and T_ℓ on it for all ℓ ≤ 47, the multiplier order O(L) and its conductor, an explicit Fibonacci basis for T₂.
- **Part 3 not found.** No census of the unit-norm sign of the quadratic coefficient fields against w_p / ε (45, 76 and the
  11_qm 142 script compute the units of ℚ(√5), ℚ(√3) at 167 only).
Changes to the plan (registered now): Part 1 runs at all six levels (seconds each) and reports the thesis's 364 affine
coefficients as reproduced or not, with the ℤ-lattice, ℓ ≤ 47, order and Fibonacci basis as the extension. Part 2 reproduces
w_p, ε, rank and L(f, 1) at the six levels (thesis numbers above are the comparison), reports the registered residue
features on the six, and extends P-154b's check to the classes mod 12 and mod 120 and to (5/p) on the 28 primes of 154's
sequence (signs taken from 154's data, not recomputed). Part 3 is new and runs as registered.
