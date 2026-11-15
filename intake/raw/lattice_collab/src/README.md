# Desert RH — Lean proof program

Latest proof: [V306 SC1 conditional endpoint](research/candidates/v306-sc1-flip/SC1Flip.lean) (Stages A and B, independently reviewed). `riemannHypothesis_of_SC1 : SC1 sigma -> RiemannHypothesis`: for one fixed sign, one shared affine-in-log fit per block and one flip of the kernel difference (proved), a one-sided x^(1/2+eps) bound on the fitted block-relative Chebyshev error on head, tail and terminal value implies actual Mathlib RH. SC1 is a sufficient condition and remains **OPEN**; RH is not proved. Standard axioms only.

Latest proof: [V305 one-sided projected RH bridge](research/candidates/v305-one-sided-projected-rh-bridge/publication/RELEASE.json), with [checkout reproduction](research/candidates/v305-one-sided-projected-rh-bridge/publication/REPRODUCE.md). For one fixed sign, a subpower bound on the actual projected signed reader at every sufficiently large real start and each width2/4 implies actual Mathlib RH. All analytic suppliers are proved. The arithmetic premise remains **OPEN**, and RH is not proved. Independent44-target reproduction and108candidate/51surface standard-axiom audits passed.

Previous proof: [V304 universal absolute representation-cost lower bound](research/candidates/v304-optimized-split-lower-bound/publication/RELEASE.json), with [checkout reproduction](research/candidates/v304-optimized-split-lower-bound/REPRODUCE.md). This constrains the unequal-split dictionary; RH and the required signed bound remain open.

**V303 (Lean, finite representation and cost bound):** exact unequal-split
representations retain every positive column. The universal construction has
internal cost ≤24 L TV(k); its actual V298 kernel corollary applies at integer
x≥256 and widths 2 or 4 with an explicit square-root cost bound. Both boundary
jumps are retained. Two fresh 34-module builds and the complete 246-constant
axiom audit match; independent mathematical and projection reviews pass.
This does not prove the stronger subpower bound H or RH.
[V303 release](research/candidates/v303-unequal-split-variation/publication/RELEASE.json) · [scope and reproduction](research/candidates/v303-unequal-split-variation/README.md).

**V298 (Lean, unconditional identities/bound and conditional RH implication):**
the exact projected kernel annihilates constants and log n. For every real
x >= 256 and width 2 or 4, its actual compensated reader plus the complete
signed lower-column sum is bounded by `13*C0*(1+log(4*x))`. Neither summand is
separately bounded. `ProjectedTwoWidthBound`—the all-epsilon subpower bound
for both projected readers—implies Mathlib RH, with all analytic suppliers
proved. This hypothesis remains **OPEN**. Original TwoWidthBound, S and the
moving-height implication I remain separate and open. Fresh independent
40-module reproduction and complete audits (823 candidate / 51 surface
constants; standard axioms only) passed, with zero retries.
[V298 release](research/candidates/v298-projected-reader-r1/publication/release-r2/RELEASE.json) · [reproduction](research/candidates/v298-projected-reader-r1/publication/REPRODUCE.md).

**V294 (Lean, structural):** for every real x >= 256, the complete small-prime
semiprime graph has deficit at most graphBudget under the original box/W/J_B.
For any finite set of primes within the original window, both orientations and
square partners are retained, with bound 2*graphBudget. The signed pricing
corollaries keep arbitrary signed coefficients, zero-degree vertices and the
explicit M>=0 degree-price hypothesis. No bound on the signed logarithmic main
sum or an affordable M follows. Independent nine-target rebuild,66 candidate and 41
harness permitted-axiom audits pass; all seven project objects/logs match.
[Accepted release](research/candidates/v294-semiprime-deficit-pricing/RELEASE.json). TwoWidthBound, S, I and RH remain open.

V291 P/F is independently Lean verified. For every real x >= 128 and width
2 or 4, a model satisfying the original box/W/J_B has prime-objective distance
at most `7168*(1-1/sqrt(2))*(L^2+3L)/sqrt(x)` from actual Mangoldt, where
`L=log(4x)`. With the additional J_U row, its full determinant distance is at
most that quantity plus `14336*(3L^2+7L)`. Exact real cutoffs and all prime powers
are retained. These are relative bounds; the independent absolute signed bound,
C, TwoWidthBound, S and I remain open. Nine independent Lean targets passed;
35 candidate and 24 harness constants have complete permitted-axiom audits.
[Accepted P/F release](research/candidates/v291-determinant-transfer-r1/RELEASE.json).

The preceding [V291 E/D release](research/candidates/v291-endpoint-cover/RELEASE.json)
proves the least-prime-factor coefficient bound and joint deficit supplying P/F.

[Current handoff](research/current/HANDOFF.md) · [P/F evidence and reproduction](research/candidates/v291-determinant-transfer-r1/REPRODUCE.md)

The original V176 baseline and subsequent proof releases are preserved. The
current handoff and dependency graph distinguish proved structure from open RH suppliers.
**The Riemann hypothesis remains open.**

The preserved exact all-height mixed-reader identity is

    mixedGate = c_id * G + residualGate + offProfileGate.

The arithmetic residual is uniformly bounded. V199 proves quantitative off-profile control throughout every polylog cutoff
window. V200 proves original H−G uniform transfer, including both signs of
height. V201 proves original c_id≤−5/168<0 using complete shell sizes2160/6720
and one-sided count bounds252/584. The independent mixed-reader lower bound,
signed H/G upper bound and precise RH implication remain open. Earlier sign/ascent laws and actual-height connections
are included, with their exact hypotheses and historical review evidence.

V275 is a structural bound; it closes no RH node, and the nodes S and I stay open. For real x ≥ 2 and w > 1, with blk x w = Finset.Ico ⌈x⌉₊ ⌈w·x⌉₊ (V265, copied verbatim) and Λ = mathlib vonMangoldt, DesertTargetAudit.V275.localization_bound proves the noncoprime localization bound (L): Σ_{m<n ∈ blk x w, gcd(m,n) > 1} |Λ(m) − Λ(n)|·(√n − √m)/(mn) ≤ (√w − 1)/√x·((w − 1)L(1 + L) + wL) with L = log(w·x), the owner's constant from V266 (paper source PROOF_L.md, V275); localization_bound_two and localization_bound_four are the instances w = 2 and w = 4, the blocks of TwoWidthBound. Unconditional and Mathlib only; the analytic input is harmonic_le_one_add_log. Proof: every surviving noncoprime pair has exactly one prime-power endpoint a with minFac a dividing the partner (pointwise charge bound), the weight is at most (√w − 1)x^(−3/2), multiples of p in the block are counted by b ↦ b/p, and the prime-power mass is grouped by minFac fibres with Nat.log. Meaning: shared-factor pairs contribute O_w(log² x/√x) to the pair form of detBlk; this is the constraint (L) used in the window-LP screens V273/V274, now a theorem. It is not a signed control, transfer or RH implication, and TwoWidthBound stays OPEN. The audit covers all 38 LocalizationBound constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; an independent non-author review (review/REVIEW-01.md, PASS) rebuilt it bit-identically to the author's build.

V271 is a restatement-type rigidity result; it closes no RH node, and the nodes S and I stay open. For N y0 : ℕ and g : ℕ → ℝ with 1 ≤ y0, 6·y0 ≤ N, (P) 0 ≤ g n and (B) g n ≤ log n for 1 ≤ n ≤ N, and the window divisor law (W) Σ_{e ∣ m} g e = log m for y0 ≤ m ≤ N, DesertTargetAudit.V271.window_rigidity proves g n = Λ(n) (mathlib vonMangoldt) for every 1 ≤ n ≤ N (Theorem R6 of the reviewed paper argument PROOF_R6.md, V269). Unconditional and Mathlib only; the one arithmetic input is Bertrand's postulate (Nat.exists_prime_lt_and_le_two_mul). Proof: powers of 2 (pow_two_le_log_two, pow_two_eq_log_two), one halving step [y, N] ↦ [⌈y/2⌉, N] by inclusion–exclusion at 2 and 3 and the 2-adic difference (rows_halve), downward iteration to [1, N] (rows_one), then strong induction against ArithmeticFunction.vonMangoldt_sum. Meaning: at window ratio ρ = N/y0 ≥ 6 the certificate families (P), (B), (W) determine Λ on [1, N], so they carry no fake and no estimate; this is not a signed control, transfer or RH implication. The audit covers all 42 WindowRigidity constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; an independent non-author review (review/REVIEW-01.md, PASS) rebuilt it bit-identically to the author's build.

V265 is a conditional bridge; it closes no RH node, and the nodes S and I stay open. With f n = Λ(n) − 1 (mathlib vonMangoldt), blk x w = Finset.Ico ⌈x⌉₊ ⌈w·x⌉₊ (the integers x ≤ n < w·x), detBlk x w = (Σ_{blk} n^(−1/2))(Σ_{blk} f n/n) − (Σ_{blk} 1/n)(Σ_{blk} f n·n^(−1/2)) and TwoWidthBound := ∀ ε > 0, ∃ C X₀, ∀ real x ≥ X₀, |detBlk x 2| + |detBlk x 4| ≤ C·x^ε, riemannHypothesis_of_twoWidthBound proves TwoWidthBound → RiemannHypothesis (mathlib) through the unchanged Generations.riemannHypothesis_of_twisted_bound at t = 0 (OriginalMellinRH module, imported; source hash verified). TwoWidthBound is OPEN: it is neither asserted nor evidenced. This is a reformulation-type reduction of RH to an explicit arithmetic estimate; it proves neither the uniform transfer nor the signed one-height inequality. Unconditional: abs_sum_vonMangoldt_sub_one_div_le (with _explicit: |Σ_{n≤N}(Λ(n) − 1)/n| ≤ log 4 + 4 for every N; MertensNormalization imports Mathlib only, since the pinned mathlib has no Mertens theorem); mem_blk (n ∈ blk x w ↔ x ≤ n < w·x, every real x, w); adjacent_identity (x ≥ 1: the exact identity expressing (h_B H_A − h_A H_B)(meanBlk x − meanBlk 2x) through detBlk x 4, detBlk x 2 and detBlk 2x 2, with A = blk x 2, B = blk 2x 2, h = Σ n^(−1/2), H = Σ 1/n and meanBlk x = (Σ_A f n/n)/(Σ_A 1/n)); coef_lower ((√3 − √2)/32·√x ≤ h_B H_A − h_A H_B, x ≥ 2); cutoff_recovery (a block bound |Σ_{blk x 2} f n·n^(−1/2)| ≤ C·x^ε for every ε > 0 gives Σ_{n∈Icc 1 ⌊X⌋₊} f n·n^(−1/2) = O(X^ε)); psum_symTwist_zero (psum(symTwist(vonM − 1) 0) X = 2·Σ_{n∈Icc 1 ⌊X⌋₊} f n·n^(−1/2), exact endpoint). Conditional on TwoWidthBound: mean_bound, block_bound and the main theorem. Map: TwoWidthBound — OPEN --(proved conditional bridge)--> RH. The audit covers all 84 constants (23 MertensNormalization, 61 DeterminantRHBridge) with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the imported OriginalMellinRH upstream complete audit (53 constants) uses only the same axioms; a fresh non-author reviewer's rebuild is bit-identical to the author's (objects and Audit.log).

V252 is an explicit estimate on the V251 objects; it moves no RH node. With CM M s = Σ_{p | M} log p/(p^s − 1) + ζ(s)·((M/φ(M))·Π_{p | M}(1 − p^(−s)) − 1) (mathlib riemannZeta) and env M s = 2^σ·(1 + ‖s‖(1 + 1/σ))·((M/φ(M))·2^ω(M) + 1) + Σ_{p | M} log p/(1 − p^(−σ)), σ = Re s, mixedCell_boundary_bound proves, for every s ∈ ℂ with 0 < Re s, s ≠ 1, every M ≥ 1 and every real Y ≥ 2M, ‖Σ_{k≤Y}(Λ(k) − 1)k^(−s) − R_M(Y,s) − CM M s‖ ≤ Y^(−σ)·env M s, with R_M the unchanged V251 object; the parts are pp_tail (Y ≥ 1: ‖PP_M − Σ_{p|M} log p/(p^s − 1)‖ ≤ Y^(−σ)Σ_{p|M} log p/(1 − p^(−σ))) and wheel_bound (‖B_M − ζ(s)((M/φ(M))Π(1 − p^(−s)) − 1)‖ ≤ Y^(−σ)·2^σ(1 + ‖s‖(1 + 1/σ))((M/φ(M))2^ω(M) + 1)), and totient_div_eq_sum_moebius_div gives φ(M)/M = Σ_{d|M} μ(d)/d. The analytic input is the existing Generations.norm_zeta_sub_lattice_le (legacy Generations module, imported; source hash verified). The constant grows linearly in ‖s‖, so this is not the |t|-uniform envelope observed numerically. Not proved: any statement about zeros, any signed G/H bound, growing-height statement or RH implication. The audit covers all 111 constants (51 MixedCellBoundary, 60 rebuilt MixedCellIdentities) with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the imported Generations aggregate audit uses only the same axioms; the reviewer's fresh build is bit-identical to the author's.

V251 is structural only; it moves no RH node. Over mathlib objects (Λ = vonMangoldt, μ = moebius, φ = totient), with liouv n = (−1)^Ω(n), ramSum q n = Σ_{d | gcd(q,n)} μ(q/d)·d (the Ramanujan sum c_q(n)), w s k = k^(−s) and sums over Icc 1 ⌊Y⌋₊ (Y real), for every s ∈ ℂ: mixedCell_split (M ≥ 1) proves Σ_{k≤Y}(Λ(k) − 1)·k^(−s) = R_M + PP_M + B_M, where R_M = Σ_{(k,M)=1} Λ(k)k^(−s) − (M/φ(M))·Σ_{(k,M)=1} k^(−s), PP_M = Σ_{(k,M)>1} Λ(k)k^(−s) and B_M = (M/φ(M))·Σ_{(k,M)=1} k^(−s) − Σ_{k≤Y} k^(−s); the bridge identifies the left side with the unchanged psum (twist (vonM − 1) s) Y (psum_twist_vonM_sub_one_eq, psum_mixedCell_split). PP_eq_primePowers (M ≥ 1): PP_M = Σ_{p | M prime} Σ_{a=1}^{log_p ⌊Y⌋₊} log p·(p^a)^(−s). U_eq_moebius (M ≥ 1): Σ_{k≤Y,(k,M)=1} k^(−s) = Σ_{d|M} μ(d)·d^(−s)·Σ_{m≤⌊Y/d⌋₊} m^(−s) (reproved; same shape as Generations.twisted_legendre, Sieve.lean:78, which is not separately importable). liouv_affine_gcd: λ(Mn+j) = λ(g)·λ((M/g)n + j/g) with g = gcd(j,M), whenever Mn+j ≠ 0. liouvPair_block_prod: Π_{j<p} λ(pn+j)λ(pn+j+1) = λ(n)λ(n+1) for p ≥ 1, n ≥ 1. ramanujan_liouv_sum: for squarefree q ≥ 1 and real X, Σ_{n≤X} λ(n)μ(q)c_q(n)/φ(q)·n^(−s) = φ(q)^(−1)·Σ_{d|q} d^(1−s)·Σ_{m≤⌊X/d⌋₊} λ(m)m^(−s). Not proved: the mixed-cell boundary law S = R_M + C_M(s) + O(Y^(−σ)) and its envelope (paper derivation P-MC2, queued; certified numerics only), the numerical state-independence and prime-band results (numerical discovery), any signed G/H bound, growing-height statement or RH implication. The audit covers all 62 MixedCellIdentities/MixedCellBridge constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the reviewer's fresh build is bit-identical to the author's.

V247 is a kernel lemma only; it moves no RH node. With pairKernel δ u L = (exp((δ+iu)L) − 1)/((δ+iu)² L) (δ, u, L real, cast to ℂ), pairExcess_re_le proves, for every real δ, u, L with 0 < L, |δ|L ≤ 1 and u ≠ 0, |Re[pairKernel δ u L + pairKernel (−δ) u L − 2·pairKernel 0 u L]| ≤ 36·δ²·L·min(L², 1/u²) (the pair-excess Lemma L1 of the V246 discovery report). PairExcess imports Mathlib only. The bridge module identifies the unchanged DesertTargetAudit.fixedZeroKernel δ γ X t with pairKernel δ (γ − t) (log X) (fixedZeroKernel_eq_pairKernel) and restates the bound for X > 1, |δ| log X ≤ 1, γ ≠ t (fixedZeroKernel_pairExcess_re_le). Not proved: any explicit formula for zeta, zero counting, the functional-equation pairing, the V246 near-line blindness Theorem N (conditional paper work) or its corollary node I ⇒ U_φ; no signed G/H bound, growing-height statement or RH implication follows. The audit covers all 56 PairExcess/PairExcessBridge constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the reviewer's fresh build is bit-identical to the author's.

V235 is structural only; it moves no RH node. On the original octavians it defines the TRUE nearest set `nearest x` (the minimum of normSq (x - phys c) over the whole lattice, not a descent procedure), the lexmin/lexmax rounding Q (lexsign identical to V227 l3core.lexsign on octB coordinates), the CF chain cfChain, `Admissible r x0 ds` (chain ends at 0 and every node, including x0, rounds to 0 under rule r) and `TieFree` (every nearest set is {0}). Shell reduction: if N(x) < 1/2 the 240 root inequalities decide the nearest set (shell_far, nearest_eq_closed); at the boundary N(x) <= 1/2 a norm-2 point ties iff phys c = 2x (mem_nearest_iff_of_le_half). Examples, each bundling x0 = gamma alpha^-1, alpha != 0, N(alpha) and tau(PR w) = -1 on V232 PR/tau: w114 is TieFree and Admissible under lexmin and lexmax (N(alpha) = 114); w42 (N(alpha) = 42, tau = -1 a new evaluation) and w64 are lexmin-Admissible WITH ties, with every nearest set proved explicitly, including the N(x3) = 1/2 boundary node (0, 14 tied units and W3 = 2x3); w42_not_tieFree, w42_not_lexmax, w64_not_tieFree. w42_lexmax_image gives lexmax admissibility of the negated cusp with alpha != 0, N(alpha) = 42 and tau = -1; it does not state the cusp identity x0 = gamma' alpha'^-1 for PR w42n (review note N1; true per a reviewer kernel probe, not claimed). Agreement with the greedy rcore.round_ring / euclid_cf is a docstring remark on these examples only (reviewer external cross-check, not proof). Not proved: the unrestricted E8 Voronoi lemma, minimality of 42 or 114, any signed G/H bound, growing-height statement or RH implication. The audit covers all 374 CuspAdmissibility constants with standard axioms only at default limits; the reviewer's fresh 16-target build is byte-identical to the author's and the recompiled V224/V228/V231/V232 suppliers match their reviewed builds.

V229 is structural only; it moves no RH node. On the original octavians, the imaginary norm-5 shell IsIm5 (latticeN c = 5, zero real coordinate) is the disjoint union of explicit Nodup lists O1512 and O6048 (O1512 = IsIm5 ∧ Hsplit, intrinsically), and with Psi = 1 on O6048, -4 on O1512, 0 elsewhere, carry_eigenvector proves for every c with latticeN c = 5 that the sum of Psi(latticeProduct u c) over the 240 units u is 40 * Psi c, pointwise; the double-sum carry defect is -8000 * Psi c. Eight explicit integer automorphisms of latticeProduct and latticeN preserve both lists. Not proved: generation of all of G2(2), the degree-12 harmonic link, the theta lift, the scattering block or A_Psi. The original objects and V228 definitions are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V232 is structural only; it moves no RH node. On the general-length octavian continued-fraction carry, with the right-nested product PR of digit matrices, tau = -Phi, and V230's Schur vector Zvec: for every word w with al = PR w 0 0 != 0, -1 <= tau (PR w), with equality iff Zvec (PR w) = 0, and 1 + tau = normSq Z/normSq al (integer form on original octavians). The proof is through tau = DeltaL - DeltaR for every matrix, DeltaR (PR w) = 1 for every word, and the Schur identity normSq al * DeltaL = normSq Zvec. The bound is sharp: tau = -1 on the actual digits w114 (al norm 114) and w64; the w114 Gauss-map chain satisfies the 240 strict root inequalities at every nonzero node (a strict root-inequality witness; the Voronoi-cell lemma is not proved). With J w = reverse (map octConj w), PL w = ct (PR (J w)) and tau (PL w) = -tau (PR (J w)) <= 1. 1 + tau is a structural norm, not the signed reader. The original objects and V228/V231 definitions are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V231 is structural only; it moves no RH node. With assoc a b c = (ab)c - a(bc), the 2x2 octavian matrix product mmul, the digit matrix A x = !![x, e0; e0, 0] and Phi M = polar (assoc M00 M01 M10) M11, it proves for every CommRing tau_three_digits: -Phi (A a (A b A c)) = normSq b * normSq (assoc a b c) (right-nested), with the associator vector exposed (Phi = normSq b * polar (assoc a b c) (a(bc))), and the other bracketing Phi ((A a A b) A c) = +normSq b * normSq (assoc a b c), the two products differing by !![assoc a b c,0;0,0]. Over the reals the carry is >= 0 with equality iff b = 0 or assoc a b c = 0; on original octavians it is the integer latticeN d * latticeN (assocC c d e) built from latticeProduct. Controls: the carry vanishes when the associator does, for two equal digits and for a scalar digit. Length 3 only: by the V230 exact computation tau >= 0 fails at length >= 4 (tau = -1 on actual cusps, tau >= -1 sharp), which this unit does not address. The original star, normSq, octConj, octB, latticeVec, physicalVec, latticeN and latticeProduct are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V228 is structural only; it moves no RH node. For every CommRing it proves carry_blindness: polar (star a (star b w)) w = polar (star (star a b) w) w = 2*(star a b) 0*normSq w, with polar u v = normSq(u+v) - normSq u - normSq v, so radial statistics of octavian dilations cannot see the associator. It gives an explicit 240-entry unitList with c ∈ unitList ↔ latticeN c = 1 and (shell 1).card = 240; starZ (latticeVec c) (latticeVec d) = 12•latticeVec (latticeProduct c d); left, right and conjugate multiplication by a unit permute the units; and the degree-8 certificate Σ_{r,s,t} polar(r, conj(s·t))^8 = 35942400 (coefficient, physical and shell forms), the (1,1,1) case of the V226 τ³ discovery identity. The original star, normSq, octConj, octB, starZ, latticeVec, physicalVec, latticeN and shell are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V224 is structural only; it moves no RH node. For every CommRing and u : Fin 8 -> R it proves star u u = (2*u 0)•u - normSq u•e0 and normSq u = u 0^2 + normSq(imPart u). For every original octavian u = physicalVec (latticeVec c) the trace 2*u 0 = c 0 is an integer, star u u = (c 0)•u - (latticeN c)•e0, 4*normSq(imPart u) = 4*latticeN c - c 0^2, and c 0^2 <= 4*latticeN c with equality iff imPart u = 0, iff c is an integer multiple of unitCoeff = (2,0,0,0,0,0,-1,0), the coordinates of the octavian 1. The original star, normSq, octB, latticeVec, physicalVec and latticeN are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V213 is a scoped WALL, not progress on the signed bound. It proves that there is one M>=0, the V176/V175 arithmetic remainder constant, such that for every real a>0 and every eta>0 there is T>1 with abs(V176.mixedGate X t - V159.c_id * originalMangoldtGate X t) <= M + eta for every real t>=T and every real X with 2<=X<=(Real.log t)^a. With V201 c_id<0 and the same M and T, for every height function L a window lower bound -L t <= V176.mixedGate X t gives originalMangoldtGate X t <= (L t + M + eta)/(-V159.c_id), and for every U a window upper bound originalMangoldtGate X t <= U t gives V159.c_id * U t - (M + eta) <= V176.mixedGate X t. The proof composes V176 mixedGate_arithmetic_remainder_bound, V199 actual_offProfileGate_uniform_polylog_decay and V201 actual_c_id_neg by the triangle inequality and division by -c_id>0. On these polylog windows the actual mixed reader carries no information beyond c_id times the original gate up to M + eta, so a mixedGate lower bound and a signed originalMangoldtGate upper bound are interchangeable there; V213 supplies neither bound. Heights are positive, t>=T>1; no all-real abs(t) endpoint is claimed. The original gateWeight, exact floor, taper, every prime power, carrier, mixedGate, offProfileGate and c_id are unchanged. No signed G/H bound, growing-height statement or RH implication follows. Actual height and V200-V212 retain their proved scopes; the independent signed bound and exact growing-height RH implication remain open.

Start with the [dependency map](docs/proof-map.md),
[current handoff](research/current/HANDOFF.md) and
[next proof task](research/current/NEXT_TASK.md).

## Resume with Codex, ChatGPT or Claude Code

Open this checkout and ask the agent to follow [AGENTS.md](AGENTS.md). Claude Code
has a matching [CLAUDE.md](CLAUDE.md) entry point. Then run:

```sh
python3 tools/resume.py
```

This checks the curated provenance and recorded build evidence, then displays
the next task. It does not run a new kernel build and does not need
a previous conversation, installed plugin, source Mac, or old agent process.
Restore one nonauthor coordinator, use bounded proof/discovery workers, and
save handoffs before compaction. Historical task records launch nothing.

## Build from source

Use Python 3.10+ and Elan/Lake with the committed Lean **4.28.0** toolchain.
Mathlib and its transitive dependencies are pinned in `lake-manifest.json`.
From the repository root:

```sh
lake exe cache get
python3 tools/source_inventory.py
python3 tools/build_proofs.py --with-prime --jobs 8
python3 research/candidates/v177-outer-correlation/check.py --output .build/v177-native
python3 research/candidates/v178-outer-averages/check.py --output .build/v178-native
python3 research/candidates/v179-composite-phase/check.py --output .build/v179-native
python3 research/candidates/v180-composite-polynomial/check.py --output .build/v180-native
python3 research/candidates/v181-composite-differential/check.py --output .build/v181-native
python3 research/candidates/v182-composite-rigidity/check.py --output .build/v182-native
python3 research/candidates/v183-composite-separation/check.py --output .build/v183-native
python3 research/candidates/v184-composite-sphere-sublevel/check.py --output .build/v184-native
python3 research/candidates/v185-composite-phase-regularity/check.py --output .build/v185-native
python3 research/candidates/v186-composite-ae-nonstationarity/check.py --output .build/v186-native
python3 research/candidates/v187-composite-phase-localization/check.py --output .build/v187-native
python3 research/candidates/v188-composite-phase-escape/check.py --output .build/v188-native
python3 research/candidates/v189-composite-escape-oscillation/check.py --output .build/v189-native
python3 research/candidates/v190-composite-rotation-divergence/check.py --output .build/v190-native
python3 research/candidates/v191-composite-integration/check.py --output .build/v191-native
python3 research/candidates/v192-scalar-quotient-bounds/check.py --output .build/v192-native
python3 research/candidates/v193-radial-regularizer/check.py --output .build/v193-native
python3 research/candidates/v194-actual-profile-jets/check.py --output .build/v194-native
python3 research/candidates/v195-cross-gradient-bounds/check.py --output .build/v195-native
python3 research/candidates/v196-escape-field-bounds/check.py --output .build/v196-native
python3 research/candidates/v197-uniform-escape-cost/check.py --output .build/v197-native
python3 research/candidates/v198-correlation-decay/check.py --output .build/v198-native
python3 research/candidates/v199-off-profile-gate/check.py --output .build/v199-native
python3 research/candidates/v200-original-transfer/check.py --output .build/v200-native
python3 research/candidates/v201-baseline-orientation/check.py --output .build/v201-native
python3 research/candidates/v202-signed-source-discovery/check.py --output .build/v202-native
python3 research/candidates/v203-universal-signed-laws/check.py --output .build/v203-native
python3 research/candidates/v204-cross-shell-laws/check.py --output .build/v204-native
python3 research/candidates/v205-supported-couplings/check.py --output .build/v205-native
python3 research/candidates/v206-profile-realization/check.py --output .build/v206-native
python3 research/candidates/v207-remaining-signs/check.py --output .build/v207-native
python3 research/candidates/v208-mmp-coprime/check.py --output .build/v208-native
python3 research/candidates/v209-positive-fibers/check.py --output .build/v209-native
python3 research/candidates/v210-coprime-scalars/check.py --output .build/v210-native
python3 research/candidates/v211-content-shells/check.py --output .build/v211-native
python3 research/candidates/v212-content-coprime/check.py --output .build/v212-native
python3 research/candidates/v213-window-wall/check.py --output .build/v213-native
python3 research/candidates/v224-page-quadratic/check.py --output .build/v224-author-native
python3 research/candidates/v228-product-blindness/check.py --output .build/v228-author-native
python3 research/candidates/v231-tau-three-digits/check.py --output .build/v231-author-native
python3 research/candidates/v232-carry-bound/check.py --output .build/v232-author-native
python3 research/candidates/v229-carry-eigenvector/check.py --output .build/v229-author-native
python3 research/candidates/v235-cusp-admissibility/check.py --output .build/v235-author-native
python3 research/candidates/v247-pair-excess/check.py --output .build/v247-author-native
python3 research/candidates/v251-mixed-cell-identities/check.py --output .build/v251-author-native
python3 research/candidates/v252-mixed-cell-boundary-bound/check.py --output .build/v252-author-native
python3 research/candidates/v265-determinant-rh-bridge/check.py --output .build/v265-author-native
python3 research/candidates/v271-window-rigidity/check.py --output .build/v271-author-docker --docker
python3 research/candidates/v275-localization-bound/check.py --output .build/v275-author-docker --docker
```

The first command obtains the pinned dependency packages and Mathlib cache.
The final forty-nine commands build and audit V177–213, V224, V228, V229, V231, V232, V235, V247, V251, V252, V265, V271 and V275 against that fresh baseline.
The build compiles every selected project target into a fresh ignored output
directory; it does not reuse project `.olean` files. Select a smaller job count
on a machine with less memory. Use a new `--output .build/another-run` path for
another clean build. See [build details](docs/build.md) and the
[publication validation](docs/publication.md).

## Layout

| Path | Purpose |
| --- | --- |
| `formal/modern/` | Current mathematical modules and their source dependencies |
| `formal/audits/` | Original release inventory and axiom audit modules, isolated by release |
| `formal/legacy/` | Preserved merged proof contexts and their component sources |
| `formal/*-manifest.json`, `formal/build-inventory.json` | Exact source provenance and build selection |
| `research/current/` | Minimal live state, next task, handoff and task template |
| `docs/` | Dependency map, workflow/build guidance and publication checks |
| `evidence/` | Claim coverage, immutable historical reviews and selected discovery evidence |
| `tools/` | Portable recovery, verification, build and evidence staging utilities |

The preserved baseline inventory has **145 claims**: 109 Lean verified,
4 Lean conditional, 15 paper arguments, 10 exact external results and 7 open.
The selected Lean source set includes the earlier sign groups and three RH
interfaces, not just the latest V176 dependency chain. These counts are not a
claim of 145 independent theorems or of a completed RH proof. Later verified
units are registered separately in `research/current/STATE.json` and checked
by the restart command, including V177 transport, V178 normalized sums, V179 composite phase,
V180 composite polynomials, V181 differential, V182 rigidity, V183 arithmetic
coefficient separation, V184 sphere sublevel control, V185 phase regularity,
V186 AE nonstationarity, V187 smooth localization, V188 smooth escape,
V189 ordered rotation amplitudes, V190 frame/divergence identities and V191
original-sphere integration with an explicit finite-cost correlation bound.
V192 bounds the scalar quotient and its weighted derivative. V193 proves one
radial derivative bound over all positive cutoff scales and vectors. V194 proves
one bound for actual P,Q values and first/second ambient derivatives across
all positive shells, ordered triples and the closed unit ball. V195 transfers
these to the actual cross-gradient vector and its first ambient derivative.
V196 proves uniform K/epsilon² bounds for the unchanged escape field and
its first ambient derivative, including zeros and profile matches.
V197 integrates the full ordered divergence bound to control the unchanged
composite cost uniformly by K/epsilon² for every positive epsilon.
V198 proves uniform decay C*(m^16*n^16/abs(t))^(1/7681) of the original
off-profile correlation for every nonzero real t by exact cutoff balancing.
V199 sums this through the unchanged original weighted offProfileGate and
proves its uniform smallness in every polylogarithmic cutoff window.
V200 proves exact preserving-unit/pair-integral transport and original H−G
uniform transfer through every absolute-height polylogarithmic cutoff window.
V201 proves negativity of the unchanged preserving-profile baseline through
complete-shell coverage and rigorous sufficient/necessary count bounds.
Exact preserving counts280/548 and −727/15120 remain external guidance.

V202 is a scoped polynomial-observable side branch. It does not supply natural-clock or integrated-reader noncollapse, a signed mixed-reader lower bound or an RH implication. Retain literal word history, associator defects and the K D_n commutator contribution in the next independent signed-law discovery.

See [provenance](docs/provenance.md) for the distinction between historical
evidence and fresh checks. Follow [CONTRIBUTING.md](CONTRIBUTING.md) and the
existing credential-security hooks before committing changes.
