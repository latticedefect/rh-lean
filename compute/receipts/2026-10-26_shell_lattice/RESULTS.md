VERDICT: negative

The verdict word is for the REGISTERED question (hints register H80, LIVE_PROOF section 0.4 item 9, Tom's "they are different or the same thing seen different?"): H80's reading that the two shells are the same thing seen differently, the run's (j, m) <-> (m, j) swap being the conjugation of a Q(sqrt5)-type algebra at the real place and a split one over Q, is NEG: the edge shells are not a Q(sqrt5)-type conjugation, and the coefficients come out of a signature-(2,2) lattice glued over Q(zeta_54), so the two pictures are different objects that share only a generic real-place fact. The run nevertheless found exact identities, which are TEST: the lattice derivation of the shells (the edge g = theta_S - 6 theta_eta is the half-Poisson summation, in the CM plane only, of the 9 Hom lattices between the three CM(-108) cells), the closed forms c11 = 4 sqrt(p/108) cos(pi b/27), c14 = 8 sqrt(p/108) cos(2 pi b/27), c41 = -c14/2 with the sign of C fixed by p mod 4, and the absence of a (1,3) shell (the conductor 6 of Z[6 omega]). What is found is not what was registered, and the word is not about what was found.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(1) The edge from the lattice: TEST (exact, nothing fitted).** The edge g = theta_S - 6 theta_eta is derived from the 9 Hom lattices L_ab = I_a conj(I_b) between the three CM(-108) cells. With mu_a^2 = -27, sigma(x) = mu_a x mu_b^-1 splits each L_ab into a CM plane (sigma = +1, Lambda_ab, a primitive form of discriminant -108) and a J plane (sigma = -1, also a disc -108 form in units p/108). Poisson summation on the CM plane only gives exactly g = u^-1 sum c_jm e^{-X(ju + m/u)}, X = 2 pi sqrt(p)/108, with c_jm = sqrt(p/108) sum_ab zeta_3^(b-a) sum_{beta: (108/p) n(beta) = j} sum_{xi: Q*(xi) = m} e(xi . c_ab(beta)), and E(s) = sum 2 c_jm (m/j)^((s-1)/2) K_{s-1}(2X sqrt(jm)). Checked exactly at 13 levels (167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019): the CM-plane part equals 6 theta_eta to n <= 60; j is integral; the zero modes c_{j,0} vanish; the split reproduces Sage's theta series of all 9 lattices; and the first three of these at 503 primes 167 <= p < 20000 (the three checks the survey records; see the packaging notes). The lattice series reproduces the measured edge on u in [1/3, 3] to 2.9e-15 (167), 1.7e-14 (1013), 8.3e-14 (5003), 6.6e-13 (10007), 1.5e-11 (20021), 5.5e-10 (50021), 2.5e-7 (100019), the largest differences at u ~ 1 where the measured g has a float64 cancellation floor; mpmath at 5003: g to 4.7e-16, and the Bessel series equals the Lean three-piece E to 1e-16 ... 1e-15 for t <= 22 and 5e-12 at t = 30; g(1) e^{2X} equals the measured C (3.38116049 at 167, -3.55317397 at 1013; per level 1.3e-16 ... 1.3e-8, see the notes) so k != 1 at 167 and 1013 is the other shells.
- **(2) There is no split rank-2 sublattice with norm form jm, as H80 put it: NEG for that clause.** The edge is the theta of the rank-4, signature-(2,2) lattice J plane + dual CM plane with form (108/p) n - Q*, glued by e(xi . c(beta)), weighted by zeta_3^(b-a), on the majorants u j + u^-1 m. j is the norm in units p/108 of the part of a quaternion that anticommutes with the CM element; m is the dual norm of the commuting part. Script 70's full 4-dimensional Poisson summation is Fricke; the edge is the half-Poisson in the CM plane and u -> 1/u moves it to the J plane. A term's plane is split over Q only when jm is a square ((1,1), (1,4), (4,1), (1,9)); otherwise it is non-split (Q(sqrt7) for (1,7), Q(sqrt13) for (1,13), Q(sqrt3) for (1,27)). **Q(sqrt5) never occurs:** 5 is inert in Q(omega), so jm != 5 x square, and the coefficients lie in Q(zeta_27)^+, which has no sqrt5.
- **(3) Closed forms, exact: TEST.** c11 = 4 sqrt(p/108) cos(pi b/27) with b^2 = -p (mod 27), b = (p-1)/2 (mod 2): one Weil-representation coefficient at the class of norm -p/108 in the discriminant group Z/2 x Z/54 of Z[6 omega], from the single diagonal pair at the W-fixed (Frob_p-fixed) cell, at 13/13 levels, weight 1 for every character row (which explains C_photon = C_eta). kappa(p mod 27) = 4|cos(pi b/27)| = 1.58432 (p = 8), 1.14721 (14), 2.38863 (17), 3.57453 (11): a quadratic Gauss-sum-type quantity, NOT the cubic residue symbol; the sign of C is set by p mod 4 (the parity of b); all 13 signs are reproduced, including 29033 (+) against 29303 (-), both = 8 mod 27. c14 = 8 sqrt(p/108) cos(2 pi b/27), c41 = -c14/2, Delta = c14 - c41 = 12 sqrt(p/108) cos(2 pi b/27); lattice against the front_law one-point reading of Delta: 5003 -56.048 vs -55.905 (the 0.26% is the one-point reading, which ignores (1,7) and higher; the same reading applied to the lattice g gives -55.905376); 10007 -33.129 vs -33.145; 20021 -136.506 vs -136.51; 50021 -74.068 vs -74.068; 100019 218.072 vs 218.07. The whole table depends only on p mod 108: each level's table is one Galois automorphism of Q(zeta_54) applied to the 5003 table (by p mod 27), times +-1 on the entries with j and m both odd (by p mod 4). Holdout: 503/503 primes to 20000, all 18 classes mod 108.
- **(4) The (1,3) shell does not exist, for a lattice reason: TEST.** j and m are values of primitive disc -108 forms (1, 4, 7, 9, 13, 16, 19, 25, 27, 28, ...); 3 is never one, since any form [3, b, c] of disc -108 is imprimitive: the cause is the conductor 6 of Z[6 omega] (3 | 6), not the Moebius correction. H78's naive sum over k of r_K(k) r_K(108n - pk) fails at k >= 2 for the related reason that the Z[omega] counts are nonzero at k = 3. Measured room: |c13|/sqrt(p/108) <= 2e-11 (5003), 5e-10 (10007), 3e-7 (20021), against |c14|/sqrt(p/108) = 5.49, 2.29, 6.68; the next odd-channel pairs are (1,7)/(7,1) at 5.29 X and (1,9)/(9,1) at 6 X.
- **(5) Tom's question: different things.** The only shared fact is generic at the real place. The run's shells are exact lattice objects (the half-Poisson of the CM-cell Hom lattices) with Weil-representation coefficients in Q(zeta_27)^+ moved by Gal(Q(zeta_54)/Q) as p varies mod 108; the thesis's shells (Ch.4 section 4.5.2c, "Shell 1 | 4 = sigma_1 ... Shell 2 | 4 phi^2" of the E8 golden fold, swapped by sqrt5 -> -sqrt5) are a different object. No edge plane is ever over Q(sqrt5); "split over Q versus not" does not separate the pictures (the run has both); Q(sqrt d) x R = R + R holds for every plane and carries nothing specific to sqrt5; the 167 golden Q(sqrt5) lives in the spectral weights (3/2)(1 +- 1/sqrt5), which cancel in S(n), not in the shells. What H80 gets right, now concrete: the window is the definite CM theta, the edge is an indefinite (2,2) Siegel theta whose Mellin transform is K-Bessel, and the map exchanging the two planes is Fricke/Poisson, not Galois.
- **Conjecture (what is missing).** For all p = 2 mod 3, E_p = sum 2 sqrt(p/108) w_jm(p mod 108) (m/j)^((s-1)/2) K_{s-1}(4 pi sqrt(jmp)/108), with w_jm a finite Weil-representation (theta-lift) formula for the (2,2) lattice. For: I3 and I4 have this form; Galois covariance at 13 levels. Against: only c11, c14, c41 are in closed form; "the carrier is the W-fixed cell" is read off, not derived; some exact zeros (c44, c99, ...) are unexplained; nothing bears on zeros of L(eta) or RH.
- **Lean candidates (not nodes).** The half-Poisson identity (needs a rank-2 version of Mathlib's `Complex.tsum_exp_neg_quadratic`); Mathlib has no Bessel K (the Prove2me FLT `besselKernel` cluster is being ported as unit 6 on `replan/unit6-bessel`); neither `StripLevel.fricke` nor the sealed `F_sub_L_eq` sees the lattice split. No Lean was written or built here.

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H80 (the two shells are one conjugation):** UNTESTED -> TOUCHED NEG for the identification (the real-place fact is generic; the shells are a (2,2) Siegel theta over Q(zeta_54), not a Q(sqrt5)-type conjugation), with the lattice derivation of the shells, the closed forms and the (1,3) absence as TEST.
- **H79 (the edge theta as a sum of two-sided shells):** line added, status unchanged (UNTESTED beyond the leading shell in its own words): c11, c14, c41, kappa and the sign of C are now derived; the shell set is the set of values of disc -108 forms; the general c_jm is H81.
- **H78 (S3 structure, D(N0), the harmonic first moment):** line added, status unchanged: the k >= 2 failure of the naive sum has the cause named in (4).
- **H81 (new, from this run):** the edge as the half-Poisson of the CM-cell Hom lattices; the general w_jm formula; UNTESTED for the general formula.

## Packaging notes (not part of the agent's text)
- **What was and was not rerun at packaging.** The exact part (`compute/sage/shell_lattice.sage`, the agent's `sl_build.sage`) at p = 167 (JM 150), 1013 (JM 100), 5003 (JM 60) from the repository root in 4 - 6 s each: `sl_<p>.json` byte-identical to the agent's (`cmp`), the logs equal except the time stamps and the added rule lines; the rule prints `IDENTITIES (exact part) at p = <p>: hold` at all three; also at the five survey primes 173, 191, 257, 431, 911 (JM 40), where the pre-fix enumerator had failed one theta check: they hold. The driver's rule (7 lines: theta split, CM part = 6 theta_eta, j integral, zero modes, support in the values of the disc -108 forms with no 3, 5 to an even power in jm, the three closed forms exactly in Q(zeta_54)) is for the lattice identities only and does not decide the registered question. Not rerun: the numeric comparison with the measured edge, the mpmath check, the survey, the Galois check, the bound on c13 (inputs listed in RUN.md).
- **New at packaging, a check on the agent's statement that the carrier is the W-fixed cell** (`compute/sage/shell_lattice/sl_carrier_check.sage`, `data/carrier_check.log`): at each of the 13 levels exactly one of the 9 pairs has both a principal J plane and a principal dual CM plane, it is the diagonal pair (a, a), and a is the W-fixed cell (167, 1013 from `wfixed.log`; 5003, 20021, 50021 from `fl_common.FIXCELL`; the other eight from front_law's `fix_<p>.json`): 13/13. The statement is a measurement of which cell, not a derivation from Frob_p.
- **"g(1) e^{2X} equals the measured C to 15 digits"** (the agent, with 167 and 1013 as examples) is true at 167 (relative difference 1.3e-16), 1013 (2.1e-15), 5003 (1.2e-14), 10007 (7.7e-15); at 20021 it is 1.0e-12, at 50021 1.9e-10, at 100019 1.3e-8, the float64 floor of the measured g (`num2_<p>.json`).
- **"The first three [checks] at 503 primes"** (the agent): the survey records three checks per prime (`split_reproduces_theta`, `Kpart_is_6theta_eta`, `j_integral`), not the agent's list (a) - (d); the zero modes c_{j,0} = 0 and the closed forms at the 13 levels are in `aggregate.log` (zero modes: True at 13/13); the survey also tested the closed forms (503/503). `survey_check.log` says "all true at 498" of 503: the five failures are the pre-fix enumerator (RUN.md "The two bugs"); the survey was not rerun.
- **"Delta measured" is front_law's one-point reading** of g_odd(2) assuming only the (1,4)/(4,1) shells, not a direct measurement of c14 - c41; "agrees with the printed measured values" means that reading. The measured g_odd(2) agrees with the lattice to 7 digits at 5003 - 20021 (-9.928447e-07, -6.431849e-10, -1.709432e-13) and to 2.5e-4 at 50021; at 100019 both numbers are at the float floor (1.2e-29 measured against 5.9e-31 lattice).
- **The zero cells of T4 are eight, not five.** In the grid of T4 the empty cells are (4,4), (4,28), (9,9), (9,27), (16,4), (16,28), (28,4), (28,28) (the agent's text lists the first five of the pattern). Read from the stored tables (`sl_<p>.json`, nonzero entries only, j, m <= JM): **no entry with j and m both even occurs at any of the 13 levels**, and m = 16 and j = 27 occur at none of them although 16 and 27 are values of disc -108 forms (I2 is an inclusion, not an equality). Not explained here. Also checked on the survey rows: |c11|/sqrt(p/108) takes exactly 9 values on the 9 classes of p mod 27 (3.341951, 2.744967, 1.584319, 3.574531, 1.147213, 2.388634, 0.232579, 3.892179, 3.972953 at 2, 5, 8, 11, 14, 17, 20, 23, 26), and its sign is single-valued in (p mod 27, p mod 4).
- **The Galois check compares 12 levels against the 5003 table** on j, m <= 28 (`galois.log`); it is a check, not a derivation of the automorphism a from p mod 27 (the agent's statement "a is fixed by p mod 27 through b" is read from the 12 pairs).
- **Departures from the proposal.** (1) The survey and the Galois check were added after the 13 levels passed (the survey is a holdout only for the closed forms, which were found from the 13 levels); (2) the six 29xxx levels have exact tables and signs but no measured edge in this run; (3) the first `sl_num.py` (direct lattice sum against the measured edge) printed to the terminal and was not saved; its role is taken by `sl_num2.py` (T3).
- **Pre-registered readings (proposal.md) as met.** P1 PASS (exact; the 1e-10 line met at 5003; 50021 and 100019 at the measured float floor). P2 PASS for integral j and the plane swap, as a (2,2) structure; the "split rank-2 sublattice with norm form jm" does not exist. P3 PASS (kappa exact, 13/13 signs, Delta at 20021 and 50021 well inside 1e-2). P4 PASS (no lattice (1,3); 8e-14 at 5003 with nothing fitted). Refutation of H80's "same object": met.
- **Where things are.** json in `data/`: `sl_<p>.json` (13 levels), `num2_<p>.json` (7), `aggregate.json`, `galois.json`, `bound13.json`, `verify_mp_5003.json`, `survey_check.json`, `survey_a.jsonl`, `survey_b.jsonl`, `wfixed.log`; packaging: `rerun_driver_<p>/`, `carrier_check.log`, `survey_build_logs.txt`, `survey_pre_fix_enumerator/` (BUGGY, labelled), `survey_after_fix_enumerator/`. Logs: `log.txt`. Tables: the appendix and `tables.md`.
- **The register's line numbers.** The brief cites the clauses at main 2470a33; the worktree is that commit, so the line numbers quoted in the section 8 entry are the file's as it stands.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 13:04 EDT, copied unchanged after this line, with its title and file pointers kept as written; its first paragraph, which begins with the word that the receipts index would otherwise read as the verdict, is quoted with a `>`; then its appendix tables, `tables.md`, unchanged.)

> VERDICT: different objects. The edge shells come out of the quaternion lattice exactly (TEST), but as a signature-(2,2) object glued over ℚ(ζ₅₄), not as a ℚ(√5)-type conjugation; the Galois/Fricke identification of H80 holds only in the generic sense that every real quadratic plane splits over ℝ.

# exp_shell_lattice — §0.4 item 9 / H80, 2026-10-26

Folder: `/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_shell_lattice/`.
`proposal.md` was written before anything ran. Nothing under rh-lean/ or new-physics/ was modified, and nothing was copied into the repo.
The cached rows and the front_law helpers were read in place. Sage 10.9 builds the lattices from scratch (BrandtModule). Compute was about
25 min of CPU on at most 2 workers. The load average was 5–36, from other jobs.

## The identity (derived first, M1; then checked)

Take the three CM(−108) cells (optimal embeddings of ℤ[6ω], found with `build_level.sage`'s recipe) and their elements μ_a with μ_a² = −27.
For each of the 9 Hom lattices L_ab = I_a·conj(I_b) (script 70's lattices, restricted to the CM cells), σ(x) = μ_a x μ_b⁻¹ is an isometric
involution. It splits L_ab ⊗ ℚ orthogonally into a CM plane V₊ (σ = +1, the copy of K = ℚ(√−3)) and a J plane V₋. Put
Λ_ab = L_ab ∩ V₊ and let c_ab(β) ∈ Λ_ab ⊗ ℚ / Λ_ab be the coset of the α with α + β ∈ L_ab. Partial Poisson summation on Λ_ab only (rank 2)
gives, exactly,

    g(u) = θ_S(u) − 6θ_η(u) = u⁻¹ Σ_{j,m≥1} c_jm e^{−X(ju + m/u)},     X = 2π√p/108,
    c_jm = √(p/108) · Σ_{a,b} ζ₃^{b−a} Σ_{β ∈ π₋L_ab : (108/p)n(β) = j} Σ_{ξ ∈ Λ_ab^∨ : Q*_ab(ξ) = m} e(ξ·c_ab(β)),

and, by Mellin (the receipt's I1 together with the Bessel integral),

    E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η,s) = Σ_{j,m} 2c_jm (m/j)^{(s−1)/2} K_{s−1}(2X√(jm)).

Here Q*_ab = 27·G₊⁻¹ is the adjugate form of the CM plane. The identity needs four facts, each checked exactly (`sl_build.sage`). At the 13
levels 167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019 all 4 × 13 checks print True. At 503 surveyed
primes 167 ≤ p < 20000 the first three were checked:
- (a) the CM plane of every L_ab carries a primitive form of discriminant −108 (Gram determinant 27);
- (b) the J plane in units p/108 is again a primitive form of discriminant −108, so j is an integer;
- (c) the window identity holds: Σ ζ₃^{b−a} θ(Λ_ab) = 6θ_η coefficient by coefficient (n ≤ 60);
- (d) the zero modes c_{j0} (the ξ = 0 terms, u⁻¹e^{−Xju} with no m-decay) are exactly 0 for the η row.

The CM + J split also reproduces Sage's `theta_series_vector` of each of the 9 lattices to n = 60, at the 13 levels and at all 503 primes. At
five small primes (173, 191, 257, 431, 911) the survey first missed one point, at n = 60 only. That was a float-boundary bug in my enumerator,
fixed and rerun: all five then pass.

## Verdicts per part

**(1) The edge from the lattice: TEST (exact).** Nothing was fitted. The lattice series reproduces the measured edge (`fl_common.g_edge` on
the cached rows) on u ∈ [1/3, 3] (`sl_num2.py`, T3):
- relative difference 2.9e−15 (167), 1.7e−14 (1013), 8.3e−14 (5003), 6.6e−13 (10007), 1.5e−11 (20021), 5.5e−10 (50021), 2.5e−7 (100019);
- the larger numbers sit at u ≈ 1, where the measured g cancels by e^{X} and so is limited by float64 (floor 9.8e−9 at 100019);
- mpmath at 5003 (dps 40, `verify_mp_5003.log`): g from the rows equals the lattice series to 4.7e−16 at u = 0.5, 0.7, 1, 1.4, 2;
- the Bessel series for E(1+it) equals front_law's Lean three-piece form E_lean_mp to 1e−16…1e−15 at t = 0.5, 4, 9, 15, 22 and to 5e−12 at t = 30.

So the front law's "C t⁻¹e^{−X(t+1/t)}" is the (1,1) term of an exact series, and k ≠ 1 at 167 and 1013 is the other shells:
C_lattice = g(1)e^{2X} equals the measured C to 15 digits (3.3811604896 at 167, −3.5531739681 at 1013).

**(2) Is the edge a split rank-2 sublattice with norm form jm? NO in that form. What it is:**
- The edge is the theta of the rank-4, signature-(2,2) lattice J plane ⊕ dual CM plane, with form (108/p)n(β) − Q*(ξ). It is glued by the
  pairing e(ξ·c(β)) and weighted by ζ₃^{b−a}, and evaluated on the one-parameter family of majorants u·(108/p)n + u⁻¹·Q*.
- u ↦ 1/u exchanges the positive (J) and negative (dual CM) planes. For one term (β, ξ) it swaps the two null lines of the hyperbolic plane
  j x² − m y².
- In lattice terms: **j is the J-plane norm in units p/108**, where the J plane is the σ = −1 part, made of the elements that anticommute
  with the CM element (a + bJ with b ≠ 0). **m is the norm of the dual vector of the CM plane**, i.e. the Poisson-dual of the K-norm.
  Neither is "the two orientations of the embedding".
- The full 4-dimensional Poisson summation of script 70 (dual(L_ab) ≅ Fricke partner) is the Fricke map. The edge is the half-Poisson
  in the CM plane alone. ι = u ↦ 1/u moves the Poisson to the J plane.
- The plane spanned by one (β, ξ) is split over ℚ (ℚ ⊕ ℚ) exactly when jm is a square: (1,1), (1,4), (4,1), (1,9), (4,9), …. Otherwise it is
  the non-split ℚ(√jm): (1,7) gives ℚ(√7), (1,13) gives ℚ(√13), (1,27) gives ℚ(√3).
- **ℚ(√5) never occurs.** Every value of a form of discriminant −108 carries 5 to an even power (5 is inert in ℚ(ω)), so jm ≠ 5·□
  (checked on the values < 200).
- The coefficients lie in ℚ(ζ₂₇)⁺ (degree 9). That field does not contain √5 either.

**(3) c₁₁, c₁₄, c₄₁ and the sign of C: TEST, derived and exact.**
- **c₁₁ = 4√(p/108)·cos(πb/27)**, where b² ≡ −p (mod 27) and b ≡ (p−1)/2 (mod 2).
- Equivalently, c₁₁ = 2√(p/108)·Σ_{Q*(ξ)=1} e(⟨ξ, γ_p⟩), where γ_p is the class of the discriminant group of ℤ[6ω], ℤ/2 × ℤ/54, with
  q(γ_p) ≡ −p/108 (mod 1). That class is unique up to sign.
- Derivation: j = 1 needs a principal J plane and m = 1 needs a principal dual CM plane. At every level exactly one pair has both, and it is
  a diagonal pair (a, a), weight ζ₃⁰ = 1 (T5). Its j = 1 vectors ±β₁ sit in the coset γ_p, forced by n(α) + p/108 ∈ ℤ. Its m = 1 dual
  vectors are ±(0, 1), with phase e(±b/54).
- **The carrier cell a is the W-fixed cell (the cell Frob_p fixes) at all 13 levels.** For 11 levels this is against front_law's recorded
  fixed cell (FIXCELL and fix_<p>.json); for 167 and 1013 it is against B(p) directly (`wfixed.log`: fixed index 2 and 0, the carriers).
- Hence: **κ(p mod 27) = 4|cos(πb/27)|**, b = ±√(−p) mod 27: 1.58432 (≡ 8, b = ±10), 1.14721 (≡ 14, ±11), 2.38863 (≡ 17, ±8),
  3.57453 (≡ 11, ±4).
- **The sign of C is fixed by p mod 4 through the parity of b**, i.e. by the 2-part of the discriminant group; it is not a Legendre symbol.
  All 13 signs are reproduced, including 29033 (+) against 29303 (−), both ≡ 8 mod 27 (T1).
- The carrier is a diagonal pair with weight 1 for any character row. That is why front_law found C_photon = C_η: the front law's
  leading term cannot see the character.
- **κ is not the cubic residue symbol** of p, 2 or 3. It is a quadratic (Weil-representation / Gauss-sum) matrix coefficient at the 3-part
  ℤ/27, and it takes 9 distinct values on the 9 classes p ≡ 2 mod 3 (mod 27). The cubic character η only enters through the weights
  ζ₃^{b−a}, which drop out of c₁₁.
- **c₁₄ = 8√(p/108)·cos(2πb/27), c₄₁ = −c₁₄/2, Δ = c₁₄ − c₄₁ = 12√(p/108)·cos(2πb/27)**, exact at the 13 levels and at 503/503 surveyed primes.
- Against front_law's one-point readings (T2): 5003 lattice −56.048 vs measured −55.905; 10007 −33.129 vs −33.145; 20021 −136.506 vs
  −136.51; 50021 −74.068 vs −74.068; 100019 218.072 vs 218.07.
- The 0.26% at 5003 is the reading, not the lattice. The same one-point formula applied to the lattice g gives −55.905376, the measured
  number; the difference is the (1,7)/(7,1) and higher shells that the two-shell reading ignores. g_odd(2) agrees to 7 digits at 5003–20021 and to 2.5e−4 at 50021, where the measured value (4.6e−22) is at its float floor.
- The whole table is a function of p mod 108. Exactly (j, m ≤ 28), the table at any level is σ_a(table at 5003) for one σ_a ∈ Gal(ℚ(ζ₅₄)/ℚ),
  times ε = ±1 on the entries with j and m both odd (`galois.log`). Here a is fixed by p mod 27, through b, and ε by p mod 4.
- Survey (holdout: 503 primes, none used to find the forms except 167, 1013, 5003): closed forms 503/503. All 18 residues p mod 108 occur,
  and each gives one value of (c₁₁, c₁₄, c₄₁).

**(4) The (1,3) shell: does not exist, for a lattice reason.**
- j and m run over values of primitive forms of discriminant −108: {1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, …}.
- 3 is never such a value. A form [3, b, c] of discriminant −108 is forced to b = 6b″, c = 3b″² + 9, which is imprimitive.
- So the reason is **the conductor 6 of ℤ[6ω], specifically 3 | 6**. The ramified prime of ℤ[ω] has the norm-3 ideal (√−3), but the order
  of conductor 6 has no proper ideal of norm 3. The receipt's guess "if the shells are ℤ[ω]-ideal norms" fails because the shells are norms
  of the conductor-6 order and of its dual.
- It is not the Möbius correction. That correction is the related phenomenon on the un-Poissoned side: H78's naive Σ_k r_K(k)·r_K(108n − pk)
  uses ℤ[ω] counts r_K(k), nonzero at k = 3, whereas the true J-shell counts are those of disc −108 forms, zero at k = 3. H78's I5 is the
  j = 1 shell read before the Poisson step.
- Numerically, with nothing fitted: the measured edge leaves room for |c₁₃|/√(p/108) < 2e−11 at 5003, 5e−10 at 10007 and 3e−7 at 20021
  (`bound13.json`), against |c₁₄|/√(p/108) = 5.49, 2.29, 6.68.
- The next odd-channel pairs after (1,4)/(4,1) at 4X are (1,7)/(7,1) at 2√7·X = 5.29X and (1,9)/(9,1) at 6X.
- Some cells vanish exactly: c_{4,4} = c_{16,4} = c_{4,28} = c_{9,9} = c_{9,27} = 0 (T4).

**(5) Tom's question: different things, sharing only a generic real-place fact.** See the paragraph below.

## Every exact identity found (stated, checked)

1. **I1 (edge = half-Poisson of the CM-cell Hom lattices).** The formula above. Checked as described: the decomposition is exact to n = 60,
   the shell sum reproduces the measured g to the float floor at 7 levels, and the Bessel series reproduces the Lean three-piece E to 1e−15
   (5003, mpmath).
2. **I2 (support).** c_jm ≠ 0 only if j and m are values of primitive disc −108 forms. 3 ∉ support; jm ≠ 5·□.
3. **I3 (c₁₁).** c₁₁ = 4√(p/108)cos(πb/27), b² ≡ −p (27), b ≡ (p−1)/2 (2). Carried by exactly one diagonal pair, that of the W-fixed
   cell (13/13 levels); independent of the character row.
4. **I4 (the pair).** c₁₄ = 8√(p/108)cos(2πb/27), c₄₁ = −c₁₄/2.
5. **I5 (Galois covariance).** table(p) = ε^{[j,m odd]}·σ_a(table(5003)), with a determined by p mod 27 and ε by p mod 4; so the table is a
   function of p mod 108.
6. **I6 (zero modes).** c_{j,0} = 0 for the η row. For the trivial row these terms survive; they are the Eisenstein part the photon target
   absorbs (reasoned, not computed).
7. **Front law, re-derived.** g(1)e^{2X} = c₁₁ + O(e^{−(2√7−2)X}) and E = 2c₁₁K_{s−1}(2X) + 2Σ_{(j,m)≠(1,1)}…, so the receipt's I3/I4 are the
   leading term of I1. Im E(1+it) = Σ_{j<m} 2(c_jm − c_mj) sin((t/2)log(m/j)) K_{it}(2X√(jm)) exactly; the receipt's sin(t log 2) law is the
   (1,4) term.

## Derived against measured (summary; full tables in tables.md)

| p | p mod 27 | p mod 4 | c₁₁/√(p/108) lattice | measured κ, sign | C measured | C lattice (full series) | Δ lattice | Δ measured |
|---|---|---|---|---|---|---|---|---|
| 167 | 5 | 3 | +2.744967 | –, + | 3.3812 | 3.38116049 | −0.868 | – |
| 1013 | 14 | 1 | −1.147213 | 1.14721, − | −3.5532 | −3.55317397 | −30.705 | – |
| 5003 | 8 | 3 | −1.584319 | 1.58432, − | −10.783 | −10.78324061 | −56.048 | −55.905 |
| 10007 | 17 | 3 | −2.388634 | 2.38863, − | −22.993 | −22.99268842 | −33.129 | −33.145 |
| 20021 | 14 | 1 | −1.147213 | 1.14721, − | −15.62 | −15.61978453 | −136.506 | −136.51 |
| 29033 | 8 | 1 | +1.584319 | 1.58432, + | – | – | – | – |
| 29123 | 17 | 3 | −2.388634 | 2.38863, − | – | – | – | – |
| 29147 | 14 | 3 | +1.147213 | 1.14721, + | – | – | – | – |
| 29201 | 14 | 1 | −1.147213 | 1.14721, − | – | – | – | – |
| 29231 | 17 | 3 | −2.388634 | 2.38863, − | – | – | – | – |
| 29303 | 8 | 3 | −1.584319 | 1.58432, − | – | – | – | – |
| 50021 | 17 | 1 | +2.388634 | 2.38863, + | 51.406 | 51.40602033 | −74.068 | −74.068 |
| 100019 | 11 | 3 | −3.574531 | 3.5745, − | −108.78 | −108.77983377 | +218.072 | +218.07 |

Pre-registered readings, as met:
- **P1 PASS.** The decomposition is exact, the K part is 6θ_η, and the shell sum reproduces g. The 1e−10 line was met at 5003. The worst
  levels (50021 at 5.5e−10, 100019 at 2.5e−7) sit at the float floor of the measured g, not of the lattice.
- **P2 PASS for integral j and the plane swap, as a (2,2) structure.** The "split rank-2 sublattice with norm form jm" in H80's sense does
  not exist.
- **P3 PASS.** κ is exact; 13/13 signs; Δ agrees with the printed measured values at 20021 and 50021 (−136.506 vs −136.51; −74.0678 vs −74.068), well inside the 1e−2 line.
- **P4 PASS.** There is no (1,3) for a lattice reason, and the lattice predicts g at 5003 to 8e−14 with nothing fitted.

## Answer to Tom's question

"They are different or the same thing seen different?" **Different things.** The orchestrator's reading is right that they agree only at the
real place, but that agreement says nothing specific to the √5 shells.

The run's shells are now exact lattice objects:
- the edge θ_S − 6θ_η is the half-Poisson (in the CM plane only) of the Hom lattices between the three CM(−108) cells;
- j is the norm, in units p/108, of the part of a quaternion that anticommutes with the CM element;
- m is the dual norm of its commuting part;
- u ↦ 1/u moves the Poisson from one plane to the other, while script 70's full Poisson is Fricke;
- c₁₁, c₁₄, c₄₁, κ(p mod 27) and the sign of C are one Weil-representation coefficient of the discriminant group ℤ/2 × ℤ/54 of ℤ[6ω], at
  the class of norm −p/108 (I3, I4, exact at 13 levels and 503 primes).

The thesis's shells are something else. In Ch.4 §4.5.2c they are "**Shell 1** | $4 = \sigma_1$ … **Shell 2** | $4\varphi^2$" of the
Elser–Sloane fold of E₈, exchanged (in the norm pair) by √5 ↦ −√5. Four points of the lattice computation tell against identifying them:
- no edge shell plane is ever defined over ℚ(√5) (jm ≠ 5·□, since 5 is inert in ℚ(ω));
- the edge coefficients live in ℚ(ζ₂₇)⁺, which has no √5;
- the leading pairs (1,1), (1,4) are split over ℚ, while (1,7), (1,13) are non-split over ℚ(√7), ℚ(√13). So "split versus non-split over
  ℚ" does not separate the run from the thesis: the run already contains both kinds;
- "ℚ(√d) ⊗ ℝ = ℝ ⊕ ℝ turns Galois conjugation into the null-line swap" holds for every one of those planes, so the real-place coincidence
  is generic.

The Galois group that does act on the edge is Gal(ℚ(ζ₅₄)/ℚ), through p mod 108 (I5), not Gal(ℚ(√5)/ℚ). The golden ℚ(√5) of 167 is in the
spectral weights (the golden pair (3/2)(1 ± 1/√5), gross_waldspurger), which cancel in S(n). It is not in the shells.

What H80 gets right, and is now concrete:
- the window is the definite CM theta;
- the edge is an indefinite (signature (2,2)) Siegel theta whose Mellin transform is K-Bessel;
- the map exchanging the two definite planes is Fricke/Poisson, not the Galois map.

## What is missing (my judgement, as a conjecture)

**Conjecture.** For every prime p ≡ 2 mod 3, the η-row level error is

    E_p(s) = Σ_{j,m} 2√(p/108)·w_jm(p mod 108)·(m/j)^{(s−1)/2} K_{s−1}(4π√(jmp)/108),

with w_jm ∈ ℤ[ζ₅₄] ∩ ℝ given by a finite Weil-representation formula on the discriminant forms of the two disc −108 planes. The formula
would be the Siegel–Weil / Kudla–Millson theta lift of the (2,2) lattice, restricted to the SO(1,1) torus. The CM-cell structure (S₃ on the
three cells, W = Frob_p) would enter only through which pair carries which classes.

- For: I3 and I4 have this form exactly. I5 says the whole table moves by Galois with p mod 108, at 13 levels.
- Against: the general w_jm was not written down; only c₁₁, c₁₄, c₄₁ are in closed form. That the principal–principal diagonal pair is the W-fixed
  cell holds at 13/13 levels but is read off, not derived from Frob_p. Some cells vanish (c₄₄, c₉₉, …) and that is not explained. Nothing here
  bears on zeros of L(η) or on RH: the series describes how the level approaches its limit.

Lean candidate (not a node):
- "edge = half-Poisson": for a rank-4 lattice L = (Λ ⊕ M glued), Σ_{x∈L} e^{−λu n(x)} = Σ_{β∈π(L)} e^{−λu n(β)} (π/λu√det Λ) Σ_ξ e(ξ·c(β)) e^{−π²Q*(ξ)/λu}.
- Mathlib at 0df444a has the 1-D shifted Gaussian Poisson `Complex.tsum_exp_neg_quadratic` (in `Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`).
- No Bessel K was found in Mathlib (`grep -i bessel` hits only Bessel's inequality and a docstring).
- The Lean's `StripLevel.fricke` is the full Poisson. `F_sub_L_eq` is the three-piece Mellin. Neither sees the lattice split.

## Not done, and why

- The general closed form of c_jm beyond (1,1), (1,4), (4,1) was not derived. I checked the Galois covariance instead.
- The table of the D row (the Fricke dual) was not computed. "ι on the edge = S ↔ D" rests on front_law's I1 and the Lean `fricke`.
- The trivial (photon) row's table was not computed. Its c₁₁ = the η row's c₁₁ is argued from the weight-1 carrier, matching the receipt's
  5-digit C_photon = C_η.
- No Lean was written.

Files (all in the folder above):
- text: `proposal.md`, `RESULTS.md`, `tables.md`;
- scripts: `sl_build.sage`, `run_levels.sh`, `sl_num.py`, `sl_num2.py`, `sl_verify_mp.py`, `sl_aggregate.sage`, `sl_c11_survey.sage`,
  `sl_survey_check.sage`, `sl_galois.sage`, `sl_bound13.py`, `sl_wfixed.sage`, `sl_tables.py`, `dbg.py`;
- data: `sl_<p>.json` (13 levels: per-pair forms, cosets, exact c_jm), `num2_<p>.json`, `aggregate.json`, `galois.json`, `bound13.json`,
  `verify_mp_5003.json`, `survey_check.json`, `survey_a.jsonl`, `survey_b.jsonl` (503 primes);
- logs: `sl_build_<p>.log`, `num2_<p>.log`, `verify_mp_5003.log`, `aggregate.log`, `galois.log`, `survey_check.log`, `survey_json/survey_logs/`,
  `wfixed.log`.

An early exact run used Sage's `QQ % 1`, which is not the fractional part, and so printed p-independent c_jm. It was caught by the float
cross-check (`dbg.py`), fixed (`ph0 − floor(ph0)`) and every level rerun. No number above comes from the buggy run.

## Appendix: tables.md (the agent's, unchanged)

### T1. c11 from the lattice against the measured edge constant C = g(1)e^{2X} (front_law T1, c_prediction)

Closed form (derived, then checked exactly): c11 = 4 sqrt(p/108) cos(pi b/27), with b^2 = -p (mod 27) and b = (p-1)/2 (mod 2) (b mod 54 is fixed up to sign).

| p | p mod 27 | p mod 4 | b | c11/sqrt(p/108) exact (lattice) | = 4cos(pi b/27) | measured kappa (front_law) | c11 (lattice) | C measured (receipt) | C from the full lattice series g(1)e^{2X} | sign of C: measured / lattice |
|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 5 | 3 | 7 | -2*zeta54^11 + 2*zeta54^7 + 2*zeta54^2 | 2.7449665515 | - | 3.413370 | 3.3812 | 3.3811604896 | + / + |
| 1013 | 14 | 1 | 16 | 2*zeta54^16 - 2*zeta54^11 | -1.1472129308 | 1.14721 | -3.513475 | -3.5532 | -3.5531739681 | - / - |
| 5003 | 8 | 3 | 17 | 2*zeta54^17 - 2*zeta54^10 | -1.5843190642 | 1.58432 | -10.783159 | -10.7830 | -10.7832406117 | - / - |
| 10007 | 17 | 3 | 19 | 2*zeta54^10 - 2*zeta54^8 - 2*zeta54 | -2.3886343668 | 2.38863 | -22.992688 | -22.9930 | -22.9926884184 | - / - |
| 20021 | 14 | 1 | 16 | 2*zeta54^16 - 2*zeta54^11 | -1.1472129308 | 1.14721 | -15.619785 | -15.6200 | -15.6197845294 | - / - |
| 29033 | 8 | 1 | 10 | -2*zeta54^17 + 2*zeta54^10 | 1.5843190642 | 1.58432 | 25.976266 | (sign only) | - | + / + |
| 29123 | 17 | 3 | 19 | 2*zeta54^10 - 2*zeta54^8 - 2*zeta54 | -2.3886343668 | 2.38863 | -39.224359 | (sign only) | - | - / - |
| 29147 | 14 | 3 | 11 | -2*zeta54^16 + 2*zeta54^11 | 1.1472129308 | 1.14721 | 18.846430 | (sign only) | - | + / + |
| 29201 | 14 | 1 | 16 | 2*zeta54^16 - 2*zeta54^11 | -1.1472129308 | 1.14721 | -18.863880 | (sign only) | - | - / - |
| 29231 | 17 | 3 | 19 | 2*zeta54^10 - 2*zeta54^8 - 2*zeta54 | -2.3886343668 | 2.38863 | -39.297022 | (sign only) | - | - / - |
| 29303 | 8 | 3 | 17 | 2*zeta54^17 - 2*zeta54^10 | -1.5843190642 | 1.58432 | -26.096773 | (sign only) | - | - / - |
| 50021 | 17 | 1 | 8 | -2*zeta54^10 + 2*zeta54^8 + 2*zeta54 | 2.3886343668 | 2.38863 | 51.406020 | 51.4060 | 51.4060203252 | + / + |
| 100019 | 11 | 3 | 23 | 2*zeta54^14 - 2*zeta54^5 - 2*zeta54^4 | -3.5745305613 | 3.5745 | -108.779834 | -108.7800 | -108.7798337736 | - / - |

### T2. The (1,4)/(4,1) pair: lattice against the front_law odd-channel reading (odd.log)

Closed forms: c14 = 8 sqrt(p/108) cos(2 pi b/27), c41 = -c14/2, Delta = c14 - c41 = 12 sqrt(p/108) cos(2 pi b/27). The front_law Delta was read from g_odd(2) assuming only these two shells.

| p | c14 (lattice) | c41 (lattice) | Delta lattice (exact) | Delta measured (front_law, one point) | the same one-point reading applied to the lattice g | g_odd(2) measured | g_odd(2) lattice |
|---|---|---|---|---|---|---|---|
| 167 | -0.578426 | 0.289213 | -0.867638 | - | -4.398420 | -5.250429e-02 | -5.250429e-02 |
| 1013 | -20.470241 | 10.235120 | -30.705361 | - | -29.002499 | -4.401605e-03 | -4.401605e-03 |
| 5003 | -37.365468 | 18.682734 | -56.048202 | -55.905 | -55.905376 | -9.928447e-07 | -9.928447e-07 |
| 10007 | -22.085849 | 11.042925 | -33.128774 | -33.145 | -33.145457 | -6.431849e-10 | -6.431849e-10 |
| 20021 | -91.004132 | 45.502066 | -136.506198 | -136.51 | -136.505774 | -1.709432e-13 | -1.709432e-13 |
| 50021 | -49.378550 | 24.689275 | -74.067826 | -74.068 | -74.067827 | -4.612275e-22 | -4.613413e-22 |
| 100019 | 145.381468 | -72.690734 | 218.072201 | 218.07 | 218.069217 | 1.199315e-29 | 5.942457e-31 |

### T3. The edge predicted from the lattice (no fit) against the measured edge g = theta_S - 6 theta_eta on u in [1/3, 3] (61 points)

| p | X | shells kept (j, m <= JM) | max relative difference | truncation estimate | float floor of the measured g near u = 1 (cancellation e^{X} x 1e-16) |
|---|---|---|---|---|---|
| 167 | 0.752 | 148 | 2.9e-15 | 8.4e-14 | 2.1e-16 |
| 1013 | 1.852 | 100 | 1.7e-14 | 1.8e-23 | 6.4e-16 |
| 5003 | 4.115 | 52 | 8.3e-14 | 1.2e-24 | 6.1e-15 |
| 10007 | 5.820 | 49 | 6.6e-13 | 6.8e-33 | 3.4e-14 |
| 20021 | 8.232 | 37 | 1.5e-11 | 3.1e-32 | 3.8e-13 |
| 50021 | 13.012 | 37 | 5.5e-10 | 6.2e-52 | 4.5e-11 |
| 100019 | 18.399 | 37 | 2.5e-07 | 6.0e-74 | 9.8e-09 |

### T4. The coefficient matrix c_jm / sqrt(p/108) at p = 5003 (rows j = J-plane norm in units p/108, columns m = dual CM-plane norm); blank = 0

| j \ m | 1 | 4 | 7 | 9 | 13 | 19 | 25 | 27 | 28 |
|---|---|---|---|---|---|---|---|---|---|
| 1 | -1.5843 | -5.4899 | 3.3420 | 4.4534 | 3.8922 | -2.3886 | -3.5745 | 6.0000 | -3.1686 |
| 4 | 2.7450 |  | 1.5843 | -6.8229 | 3.5745 | -1.1472 | -2.3886 | -6.0000 |  |
| 7 | -6.6839 | 6.3373 | -2.2944 | -4.7392 | 7.9459 | 7.1491 | 7.7844 | -12.0000 | 13.3678 |
| 9 | 2.3696 | -8.9067 | -6.8229 |  | -4.4534 | 2.3696 | -6.8229 |  | 4.7392 |
| 13 | -7.7844 | 14.2981 | 7.9459 | -13.6459 | -6.6839 | 5.4899 | -3.1686 | 12.0000 | -15.5687 |
| 16 | -0.6977 |  | 8.2349 | -7.1088 | -7.1659 | 10.0259 | -3.4416 | 18.0000 |  |
| 19 | 4.7773 | -4.5889 | 7.1491 | -8.9067 | 5.4899 | -7.9459 | -0.4652 | -12.0000 | -9.5545 |
| 25 | -3.5745 | 4.7773 | -3.8922 | 2.3696 | 1.5843 | 0.2326 | 2.7450 | 6.0000 | -7.1491 |
| 28 | -3.1686 |  | -6.6839 | 8.9067 | 7.7844 | 4.7773 | -7.1491 | -12.0000 |  |

Support (all 13 levels, j, m <= 40): j in [1, 4, 7, 9, 13, 16, 19, 25, 28, 31, 36, 37]; m in [1, 4, 7, 9, 13, 19, 25, 27, 28, 31, 36, 37]. Values <= 60 of the three forms of disc -108: 1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37, 43, 49, 52. 3 is never a value; no (1,3) or (3,1) entry exists at any level.

### T5. The two planes of each Hom lattice L_ab at p = 5003 (reduced forms)

| (a, b) | weight zeta^(b-a) | CM plane L_ab cap K (n) | J plane (108/p) n | dual CM plane 27 G^-1 (gives m) |
|---|---|---|---|---|
| (0, 0) | zeta^0 | x^2 + 27*y^2 | x^2 + 27*y^2 | x^2 + 27*y^2 |
| (0, 1) | zeta^1 | 4*x^2 + 2*x*y + 7*y^2 | 4*x^2 - 2*x*y + 7*y^2 | 4*x^2 + 2*x*y + 7*y^2 |
| (0, 2) | zeta^2 | 4*x^2 - 2*x*y + 7*y^2 | 4*x^2 + 2*x*y + 7*y^2 | 4*x^2 - 2*x*y + 7*y^2 |
| (1, 0) | zeta^2 | 4*x^2 + 2*x*y + 7*y^2 | 4*x^2 + 2*x*y + 7*y^2 | 4*x^2 + 2*x*y + 7*y^2 |
| (1, 1) | zeta^0 | x^2 + 27*y^2 | 4*x^2 + 2*x*y + 7*y^2 | x^2 + 27*y^2 |
| (1, 2) | zeta^1 | 4*x^2 + 2*x*y + 7*y^2 | x^2 + 27*y^2 | 4*x^2 + 2*x*y + 7*y^2 |
| (2, 0) | zeta^1 | 4*x^2 - 2*x*y + 7*y^2 | 4*x^2 - 2*x*y + 7*y^2 | 4*x^2 - 2*x*y + 7*y^2 |
| (2, 1) | zeta^2 | 4*x^2 + 2*x*y + 7*y^2 | x^2 + 27*y^2 | 4*x^2 + 2*x*y + 7*y^2 |
| (2, 2) | zeta^0 | x^2 + 27*y^2 | 4*x^2 - 2*x*y + 7*y^2 | x^2 + 27*y^2 |

### T6. Survey (holdout): closed forms of c11, c14, c41 tested exactly at 503 primes p = 2 mod 3, 167 <= p < 20000

failures: []; residues mod 108 seen: 18; single-valued in p mod 108: True
