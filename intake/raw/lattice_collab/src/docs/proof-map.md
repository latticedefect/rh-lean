# RH proof map

**Goal:** prove Mathlib’s RiemannHypothesis through the actual desert/subdimension objects. **RH remains open.**

**V305 (Lean, conditional one-sided bridge):** for one fixed real sign
sigma=1 or sigma=-1, if every epsilon>0 admits C>=0 and X0>=256 such that
`sigma * Dtilde x w (Lambda-1) <= C*x^epsilon` for every real x>=X0 and each
width w=2 or4, then actual Mathlib RH follows. All analytic suppliers are
proved; the arithmetic premise `OneSidedProjectedTwoWidthBound sigma` remains
**OPEN**. Both sharp widths, every prime power, n=1 and compact corrections
are retained. Independent44-target reproduction,42matching author targets and
separate108candidate/51surface standard-axiom audits pass. This supplies a
one-sided sufficient interface, not the arithmetic estimate or a new general
analytic principle. H, original TwoWidthBound, S and moving-height I remain open.
[Accepted evidence](../research/candidates/v305-one-sided-projected-rh-bridge/publication/RELEASE.json).

**V304 (Lean, universal absolute-cost lower bound):** there are fixed c₁>0
and X₀ such that, for every natural x≥X₀, every complete unequal-split
representation of the literal width-two projected kernel costs at least
c₁·x^(1/6) in the rho-weighted absolute norm. The bound also applies to
complete prefix representations of its Mobius lift. The proof isolates
endpoint jumps using disjoint tents and even squarefree dilates. Independent
44-module reproduction and the complete 322-constant standard-axiom audit
pass. This limits this absolute-cost dictionary; it gives no signed-reader
bound, no general obstruction to other methods, and closes no RH node.
[Accepted evidence](../research/candidates/v304-optimized-split-lower-bound/publication/RELEASE.json).

**V303 (Lean, finite representation and cost bound):** every supported zero-sum
kernel with k(1)=0 has an exact representation by positive unequal-split rows,
including every positive column. The Euclidean construction has internal cost
≤24 L TV(k); the published universal endpoint retains 12(2+4/log 2)L TV(k).
For the literal zero-extended V298 kernel at integer x≥256 and widths 2 or 4,
the cost is ≤12(2+4/log 2)w(3J0+2M0)√x, with both boundary jumps retained.
Two fresh 34-module builds, 246-constant standard-axiom audits and independent
review pass. This does not supply the all-real subpower bound H or close RH.
[Accepted evidence](../research/candidates/v303-unequal-split-variation/publication/RELEASE.json).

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
[Accepted evidence](../research/candidates/v298-projected-reader-r1/publication/release-r2/RELEASE.json).

**V295 (Lean, unconditional combined bound):** for every real x >= 256 and
width 2 or 4, the original compensated reader plus its complete lower-column
sum has absolute value at most `630*(1+log(4*x))^2`. The zeta-normalized
arithmetic function, unique convolution inverse, renewal mass bound, signed
prefix bounds and exact descent are proved on the actual objects, retaining
all prime powers and real endpoints. This bounds the combination; separate
reader control and TwoWidthBound, S, I and RH remain open.
[Accepted evidence](../research/candidates/v295-full-convolution-bound/RELEASE.json).

**V294 (Lean, structural):** for every real x >= 256, the complete small-prime
semiprime graph has deficit at most graphBudget under the original box/W/J_B.
For any finite set of primes within the original window, both orientations and
square partners are retained, with bound 2*graphBudget. The signed pricing
corollaries keep arbitrary signed coefficients, zero-degree vertices and the
explicit M>=0 degree-price hypothesis. No bound on the signed logarithmic main
sum or an affordable M follows. Independent nine-target rebuild,66 candidate and 41
harness permitted-axiom audits pass; all seven project objects/logs match.
[Accepted release](../research/candidates/v294-semiprime-deficit-pricing/RELEASE.json). TwoWidthBound, S, I and RH remain open.

V291 P/F is independently Lean verified. For every real x >= 128 and width
2 or 4, a model satisfying the original box/W/J_B has prime-objective distance
at most `7168*(1-1/sqrt(2))*(L^2+3L)/sqrt(x)` from actual Mangoldt, where
`L=log(4x)`. With the additional J_U row, its full determinant distance is at
most that quantity plus `14336*(3L^2+7L)`. Exact real cutoffs and all prime powers
are retained. These are relative bounds; the independent absolute signed bound,
C, TwoWidthBound, S and I remain open. Nine independent Lean targets passed;
35 candidate and 24 harness constants have complete permitted-axiom audits.
[Accepted P/F release](../research/candidates/v291-determinant-transfer-r1/RELEASE.json).

The preceding [V291 E/D release](../research/candidates/v291-endpoint-cover/RELEASE.json)
proves the least-prime-factor coefficient bound and joint deficit supplying P/F.

[Accepted V288 release](../research/candidates/v288-endpoint-mass-r4/publication/RELEASE.json).

V275 is a structural bound; it closes no RH node, and the nodes S and I stay open. For real x ≥ 2 and w > 1, with blk x w = Finset.Ico ⌈x⌉₊ ⌈w·x⌉₊ (V265, copied verbatim) and Λ = mathlib vonMangoldt, DesertTargetAudit.V275.localization_bound proves the noncoprime localization bound (L): Σ_{m<n ∈ blk x w, gcd(m,n) > 1} |Λ(m) − Λ(n)|·(√n − √m)/(mn) ≤ (√w − 1)/√x·((w − 1)L(1 + L) + wL) with L = log(w·x), the owner's constant from V266 (paper source PROOF_L.md, V275); localization_bound_two and localization_bound_four are the instances w = 2 and w = 4, the blocks of TwoWidthBound. Unconditional and Mathlib only; the analytic input is harmonic_le_one_add_log. Proof: every surviving noncoprime pair has exactly one prime-power endpoint a with minFac a dividing the partner (pointwise charge bound), the weight is at most (√w − 1)x^(−3/2), multiples of p in the block are counted by b ↦ b/p, and the prime-power mass is grouped by minFac fibres with Nat.log. Meaning: shared-factor pairs contribute O_w(log² x/√x) to the pair form of detBlk; this is the constraint (L) used in the window-LP screens V273/V274, now a theorem. It is not a signed control, transfer or RH implication, and TwoWidthBound stays OPEN. The audit covers all 38 LocalizationBound constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; an independent non-author review (review/REVIEW-01.md, PASS) rebuilt it bit-identically to the author's build.

V271 is a restatement-type rigidity result; it closes no RH node, and the nodes S and I stay open. For N y0 : ℕ and g : ℕ → ℝ with 1 ≤ y0, 6·y0 ≤ N, (P) 0 ≤ g n and (B) g n ≤ log n for 1 ≤ n ≤ N, and the window divisor law (W) Σ_{e ∣ m} g e = log m for y0 ≤ m ≤ N, DesertTargetAudit.V271.window_rigidity proves g n = Λ(n) (mathlib vonMangoldt) for every 1 ≤ n ≤ N (Theorem R6 of the reviewed paper argument PROOF_R6.md, V269). Unconditional and Mathlib only; the one arithmetic input is Bertrand's postulate (Nat.exists_prime_lt_and_le_two_mul). Proof: powers of 2 (pow_two_le_log_two, pow_two_eq_log_two), one halving step [y, N] ↦ [⌈y/2⌉, N] by inclusion–exclusion at 2 and 3 and the 2-adic difference (rows_halve), downward iteration to [1, N] (rows_one), then strong induction against ArithmeticFunction.vonMangoldt_sum. Meaning: at window ratio ρ = N/y0 ≥ 6 the certificate families (P), (B), (W) determine Λ on [1, N], so they carry no fake and no estimate; this is not a signed control, transfer or RH implication. The audit covers all 42 WindowRigidity constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; an independent non-author review (review/REVIEW-01.md, PASS) rebuilt it bit-identically to the author's build.

V265 is a conditional bridge; it closes no RH node, and the nodes S and I stay open. With f n = Λ(n) − 1 (mathlib vonMangoldt), blk x w = Finset.Ico ⌈x⌉₊ ⌈w·x⌉₊ (the integers x ≤ n < w·x), detBlk x w = (Σ_{blk} n^(−1/2))(Σ_{blk} f n/n) − (Σ_{blk} 1/n)(Σ_{blk} f n·n^(−1/2)) and TwoWidthBound := ∀ ε > 0, ∃ C X₀, ∀ real x ≥ X₀, |detBlk x 2| + |detBlk x 4| ≤ C·x^ε, riemannHypothesis_of_twoWidthBound proves TwoWidthBound → RiemannHypothesis (mathlib) through the unchanged Generations.riemannHypothesis_of_twisted_bound at t = 0 (OriginalMellinRH module, imported; source hash verified). TwoWidthBound is OPEN: it is neither asserted nor evidenced. This is a reformulation-type reduction of RH to an explicit arithmetic estimate; it proves neither the uniform transfer nor the signed one-height inequality. Unconditional: abs_sum_vonMangoldt_sub_one_div_le (with _explicit: |Σ_{n≤N}(Λ(n) − 1)/n| ≤ log 4 + 4 for every N; MertensNormalization imports Mathlib only, since the pinned mathlib has no Mertens theorem); mem_blk (n ∈ blk x w ↔ x ≤ n < w·x, every real x, w); adjacent_identity (x ≥ 1: the exact identity expressing (h_B H_A − h_A H_B)(meanBlk x − meanBlk 2x) through detBlk x 4, detBlk x 2 and detBlk 2x 2, with A = blk x 2, B = blk 2x 2, h = Σ n^(−1/2), H = Σ 1/n and meanBlk x = (Σ_A f n/n)/(Σ_A 1/n)); coef_lower ((√3 − √2)/32·√x ≤ h_B H_A − h_A H_B, x ≥ 2); cutoff_recovery (a block bound |Σ_{blk x 2} f n·n^(−1/2)| ≤ C·x^ε for every ε > 0 gives Σ_{n∈Icc 1 ⌊X⌋₊} f n·n^(−1/2) = O(X^ε)); psum_symTwist_zero (psum(symTwist(vonM − 1) 0) X = 2·Σ_{n∈Icc 1 ⌊X⌋₊} f n·n^(−1/2), exact endpoint). Conditional on TwoWidthBound: mean_bound, block_bound and the main theorem. Map: TwoWidthBound — OPEN --(proved conditional bridge)--> RH. The audit covers all 84 constants (23 MertensNormalization, 61 DeterminantRHBridge) with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the imported OriginalMellinRH upstream complete audit (53 constants) uses only the same axioms; a fresh non-author reviewer's rebuild is bit-identical to the author's (objects and Audit.log).

V252 is an explicit estimate on the V251 objects; it moves no RH node. With CM M s = Σ_{p | M} log p/(p^s − 1) + ζ(s)·((M/φ(M))·Π_{p | M}(1 − p^(−s)) − 1) (mathlib riemannZeta) and env M s = 2^σ·(1 + ‖s‖(1 + 1/σ))·((M/φ(M))·2^ω(M) + 1) + Σ_{p | M} log p/(1 − p^(−σ)), σ = Re s, mixedCell_boundary_bound proves, for every s ∈ ℂ with 0 < Re s, s ≠ 1, every M ≥ 1 and every real Y ≥ 2M, ‖Σ_{k≤Y}(Λ(k) − 1)k^(−s) − R_M(Y,s) − CM M s‖ ≤ Y^(−σ)·env M s, with R_M the unchanged V251 object; the parts are pp_tail (Y ≥ 1: ‖PP_M − Σ_{p|M} log p/(p^s − 1)‖ ≤ Y^(−σ)Σ_{p|M} log p/(1 − p^(−σ))) and wheel_bound (‖B_M − ζ(s)((M/φ(M))Π(1 − p^(−s)) − 1)‖ ≤ Y^(−σ)·2^σ(1 + ‖s‖(1 + 1/σ))((M/φ(M))2^ω(M) + 1)), and totient_div_eq_sum_moebius_div gives φ(M)/M = Σ_{d|M} μ(d)/d. The analytic input is the existing Generations.norm_zeta_sub_lattice_le (legacy Generations module, imported; source hash verified). The constant grows linearly in ‖s‖, so this is not the |t|-uniform envelope observed numerically. Not proved: any statement about zeros, any signed G/H bound, growing-height statement or RH implication. The audit covers all 111 constants (51 MixedCellBoundary, 60 rebuilt MixedCellIdentities) with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the imported Generations aggregate audit uses only the same axioms; the reviewer's fresh build is bit-identical to the author's.

V251 is structural only; it moves no RH node. Over mathlib objects (Λ = vonMangoldt, μ = moebius, φ = totient), with liouv n = (−1)^Ω(n), ramSum q n = Σ_{d | gcd(q,n)} μ(q/d)·d (the Ramanujan sum c_q(n)), w s k = k^(−s) and sums over Icc 1 ⌊Y⌋₊ (Y real), for every s ∈ ℂ: mixedCell_split (M ≥ 1) proves Σ_{k≤Y}(Λ(k) − 1)·k^(−s) = R_M + PP_M + B_M, where R_M = Σ_{(k,M)=1} Λ(k)k^(−s) − (M/φ(M))·Σ_{(k,M)=1} k^(−s), PP_M = Σ_{(k,M)>1} Λ(k)k^(−s) and B_M = (M/φ(M))·Σ_{(k,M)=1} k^(−s) − Σ_{k≤Y} k^(−s); the bridge identifies the left side with the unchanged psum (twist (vonM − 1) s) Y (psum_twist_vonM_sub_one_eq, psum_mixedCell_split). PP_eq_primePowers (M ≥ 1): PP_M = Σ_{p | M prime} Σ_{a=1}^{log_p ⌊Y⌋₊} log p·(p^a)^(−s). U_eq_moebius (M ≥ 1): Σ_{k≤Y,(k,M)=1} k^(−s) = Σ_{d|M} μ(d)·d^(−s)·Σ_{m≤⌊Y/d⌋₊} m^(−s) (reproved; same shape as Generations.twisted_legendre, Sieve.lean:78, which is not separately importable). liouv_affine_gcd: λ(Mn+j) = λ(g)·λ((M/g)n + j/g) with g = gcd(j,M), whenever Mn+j ≠ 0. liouvPair_block_prod: Π_{j<p} λ(pn+j)λ(pn+j+1) = λ(n)λ(n+1) for p ≥ 1, n ≥ 1. ramanujan_liouv_sum: for squarefree q ≥ 1 and real X, Σ_{n≤X} λ(n)μ(q)c_q(n)/φ(q)·n^(−s) = φ(q)^(−1)·Σ_{d|q} d^(1−s)·Σ_{m≤⌊X/d⌋₊} λ(m)m^(−s). Not proved: the mixed-cell boundary law S = R_M + C_M(s) + O(Y^(−σ)) and its envelope (paper derivation P-MC2, queued; certified numerics only), the numerical state-independence and prime-band results (numerical discovery), any signed G/H bound, growing-height statement or RH implication. The audit covers all 62 MixedCellIdentities/MixedCellBridge constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the reviewer's fresh build is bit-identical to the author's.

V247 is a kernel lemma only; it moves no RH node. With pairKernel δ u L = (exp((δ+iu)L) − 1)/((δ+iu)² L) (δ, u, L real, cast to ℂ), pairExcess_re_le proves, for every real δ, u, L with 0 < L, |δ|L ≤ 1 and u ≠ 0, |Re[pairKernel δ u L + pairKernel (−δ) u L − 2·pairKernel 0 u L]| ≤ 36·δ²·L·min(L², 1/u²) (the pair-excess Lemma L1 of the V246 discovery report). PairExcess imports Mathlib only. The bridge module identifies the unchanged DesertTargetAudit.fixedZeroKernel δ γ X t with pairKernel δ (γ − t) (log X) (fixedZeroKernel_eq_pairKernel) and restates the bound for X > 1, |δ| log X ≤ 1, γ ≠ t (fixedZeroKernel_pairExcess_re_le). Not proved: any explicit formula for zeta, zero counting, the functional-equation pairing, the V246 near-line blindness Theorem N (conditional paper work) or its corollary node I ⇒ U_φ; no signed G/H bound, growing-height statement or RH implication follows. The audit covers all 56 PairExcess/PairExcessBridge constants with standard axioms only (propext, Classical.choice, Quot.sound) at default limits; the reviewer's fresh build is bit-identical to the author's. The V246 discovery (coordination workspace) shows, as conditional paper work, that node I ⇒ U_φ (if all but finitely many zeros satisfy |β − ½| ≤ φ(|γ|+3), then RH); this is a necessary consequence under review, not a replacement sufficient obligation, and it does not refute node I.

V235 is structural only; it moves no RH node. On the original octavians it defines the TRUE nearest set `nearest x` (the minimum of normSq (x - phys c) over the whole lattice, not a descent procedure), the lexmin/lexmax rounding Q (lexsign identical to V227 l3core.lexsign on octB coordinates), the CF chain cfChain, `Admissible r x0 ds` (chain ends at 0 and every node, including x0, rounds to 0 under rule r) and `TieFree` (every nearest set is {0}). Shell reduction: if N(x) < 1/2 the 240 root inequalities decide the nearest set (shell_far, nearest_eq_closed); at the boundary N(x) <= 1/2 a norm-2 point ties iff phys c = 2x (mem_nearest_iff_of_le_half). Examples, each bundling x0 = gamma alpha^-1, alpha != 0, N(alpha) and tau(PR w) = -1 on V232 PR/tau: w114 is TieFree and Admissible under lexmin and lexmax (N(alpha) = 114); w42 (N(alpha) = 42, tau = -1 a new evaluation) and w64 are lexmin-Admissible WITH ties, with every nearest set proved explicitly, including the N(x3) = 1/2 boundary node (0, 14 tied units and W3 = 2x3); w42_not_tieFree, w42_not_lexmax, w64_not_tieFree. w42_lexmax_image gives lexmax admissibility of the negated cusp with alpha != 0, N(alpha) = 42 and tau = -1; it does not state the cusp identity x0 = gamma' alpha'^-1 for PR w42n (review note N1; true per a reviewer kernel probe, not claimed). Agreement with the greedy rcore.round_ring / euclid_cf is a docstring remark on these examples only (reviewer external cross-check, not proof). Not proved: the unrestricted E8 Voronoi lemma, minimality of 42 or 114, any signed G/H bound, growing-height statement or RH implication. The audit covers all 374 CuspAdmissibility constants with standard axioms only at default limits; the reviewer's fresh 16-target build is byte-identical to the author's and the recompiled V224/V228/V231/V232 suppliers match their reviewed builds.

V229 is structural only; it moves no RH node. On the original octavians, the imaginary norm-5 shell IsIm5 (latticeN c = 5, zero real coordinate) is the disjoint union of explicit Nodup lists O1512 and O6048 (O1512 = IsIm5 ∧ Hsplit, intrinsically), and with Psi = 1 on O6048, -4 on O1512, 0 elsewhere, carry_eigenvector proves for every c with latticeN c = 5 that the sum of Psi(latticeProduct u c) over the 240 units u is 40 * Psi c, pointwise; the double-sum carry defect is -8000 * Psi c. Eight explicit integer automorphisms of latticeProduct and latticeN preserve both lists. Not proved: generation of all of G2(2), the degree-12 harmonic link, the theta lift, the scattering block or A_Psi. The original objects and V228 definitions are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V232 is structural only; it moves no RH node. On the general-length octavian continued-fraction carry, with the right-nested product PR of digit matrices, tau = -Phi, and V230's Schur vector Zvec: for every word w with al = PR w 0 0 != 0, -1 <= tau (PR w), with equality iff Zvec (PR w) = 0, and 1 + tau = normSq Z/normSq al (integer form on original octavians). The proof is through tau = DeltaL - DeltaR for every matrix, DeltaR (PR w) = 1 for every word, and the Schur identity normSq al * DeltaL = normSq Zvec. The bound is sharp: tau = -1 on the actual digits w114 (al norm 114) and w64; the w114 Gauss-map chain satisfies the 240 strict root inequalities at every nonzero node (a strict root-inequality witness; the Voronoi-cell lemma is not proved). With J w = reverse (map octConj w), PL w = ct (PR (J w)) and tau (PL w) = -tau (PR (J w)) <= 1. 1 + tau is a structural norm, not the signed reader. The original objects and V228/V231 definitions are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V231 is structural only; it moves no RH node. With assoc a b c = (ab)c - a(bc), the 2x2 octavian matrix product mmul, the digit matrix A x = !![x, e0; e0, 0] and Phi M = polar (assoc M00 M01 M10) M11, it proves for every CommRing tau_three_digits: -Phi (A a (A b A c)) = normSq b * normSq (assoc a b c) (right-nested), with the associator vector exposed (Phi = normSq b * polar (assoc a b c) (a(bc))), and the other bracketing Phi ((A a A b) A c) = +normSq b * normSq (assoc a b c), the two products differing by !![assoc a b c,0;0,0]. Over the reals the carry is >= 0 with equality iff b = 0 or assoc a b c = 0; on original octavians it is the integer latticeN d * latticeN (assocC c d e) built from latticeProduct. Controls: the carry vanishes when the associator does, for two equal digits and for a scalar digit. Length 3 only: by the V230 exact computation tau >= 0 fails at length >= 4 (tau = -1 on actual cusps, tau >= -1 sharp), which this unit does not address. The original star, normSq, octConj, octB, latticeVec, physicalVec, latticeN and latticeProduct are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V228 is structural only; it moves no RH node. For every CommRing it proves carry_blindness: polar (star a (star b w)) w = polar (star (star a b) w) w = 2*(star a b) 0*normSq w, with polar u v = normSq(u+v) - normSq u - normSq v, so radial statistics of octavian dilations cannot see the associator. It gives an explicit 240-entry unitList with c ∈ unitList ↔ latticeN c = 1 and (shell 1).card = 240; starZ (latticeVec c) (latticeVec d) = 12•latticeVec (latticeProduct c d); left, right and conjugate multiplication by a unit permute the units; and the degree-8 certificate Σ_{r,s,t} polar(r, conj(s·t))^8 = 35942400 (coefficient, physical and shell forms), the (1,1,1) case of the V226 τ³ discovery identity. The original star, normSq, octConj, octB, starZ, latticeVec, physicalVec, latticeN and shell are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V224 is structural only; it moves no RH node. For every CommRing and u : Fin 8 -> R it proves star u u = (2*u 0)•u - normSq u•e0 and normSq u = u 0^2 + normSq(imPart u). For every original octavian u = physicalVec (latticeVec c) the trace 2*u 0 = c 0 is an integer, star u u = (c 0)•u - (latticeN c)•e0, 4*normSq(imPart u) = 4*latticeN c - c 0^2, and c 0^2 <= 4*latticeN c with equality iff imPart u = 0, iff c is an integer multiple of unitCoeff = (2,0,0,0,0,0,-1,0), the coordinates of the octavian 1. The original star, normSq, octB, latticeVec, physicalVec and latticeN are unchanged. No signed G/H bound, growing-height statement or RH implication follows.

V213 is a scoped WALL, not progress on the signed bound. It proves that there is one M>=0, the V176/V175 arithmetic remainder constant, such that for every real a>0 and every eta>0 there is T>1 with abs(V176.mixedGate X t - V159.c_id * originalMangoldtGate X t) <= M + eta for every real t>=T and every real X with 2<=X<=(Real.log t)^a. With V201 c_id<0 and the same M and T, for every height function L a window lower bound -L t <= V176.mixedGate X t gives originalMangoldtGate X t <= (L t + M + eta)/(-V159.c_id), and for every U a window upper bound originalMangoldtGate X t <= U t gives V159.c_id * U t - (M + eta) <= V176.mixedGate X t. The proof composes V176 mixedGate_arithmetic_remainder_bound, V199 actual_offProfileGate_uniform_polylog_decay and V201 actual_c_id_neg by the triangle inequality and division by -c_id>0. On these polylog windows the actual mixed reader carries no information beyond c_id times the original gate up to M + eta, so a mixedGate lower bound and a signed originalMangoldtGate upper bound are interchangeable there; V213 supplies neither bound. Heights are positive, t>=T>1; no all-real abs(t) endpoint is claimed. The original gateWeight, exact floor, taper, every prime power, carrier, mixedGate, offProfileGate and c_id are unchanged. No signed G/H bound, growing-height statement or RH implication follows. Actual height and V200-V212 retain their proved scopes; the independent signed bound and exact growing-height RH implication remain open.

```mermaid
flowchart TD
  V305H["OPEN: one FIXED sign; every epsilon, real start, each width2/4"]
  V305H -->|"LEAN V305 conditional implication; analytic suppliers proved"| R
  V298B["LEAN V298: constant/log annihilation and complete projected combination bound"]
  V295 --> V298B
  V303["LEAN V303: exact unequal-split representation; finite variation cost, actual integer-start sqrt bound"]
  V298B -->|"Literal projected kernel"| V303
  V304["LEAN V304: every complete width-two split representation costs at least c*x^(1/6); absolute cost only"]
  V303 -->|"Same actual kernel and dictionary"| V304
  V298H["OPEN: ProjectedTwoWidthBound, all epsilon and both widths"]
  V298B -. "Independent signed estimate still required" .-> V298H
  V298H -->|"LEAN V298 conditional implication; analytic suppliers proved"| R
  V287L["V287 scalar-charge suppliers: rebuilt and audited"]
  V288J["V288: endpoint mass bound and bounded-twist domination; structural"]
  V287L --> V288J
  V291ED["V291: composite coefficient lower bounds and joint deficit; structural"]
  V288J --> V291ED
  V291PF["V291 P/F: feasible-model distance from actual determinant; structural"]
  V291ED --> V291PF
  V295["LEAN V295 actual full-convolution combination: 630 log-squared bound"]
  V291PF --> V295
  V282Objects --> V295
  V294G["V294 semiprime deficits and signed pricing; structural"]
  V291ED --> V294G
  V282Objects["V282 original kernel, determinant and exact partition"] --> V291PF
  T275["V275 noncoprime localization bound (structural, no node):<br/>Σ_{m<n∈blk x w, gcd>1} |Λm − Λn|(√n − √m)/(mn) ≤ (√w − 1)/√x·((w − 1)L(1 + L) + wL); S and I unchanged"]
  T271["V271 window rigidity at ratio 6 (restatement-type, no node):<br/>N ≥ 6·y0, 0 ≤ g ≤ log, Σ_{e|m} g = log m on [y0, N] ⇒ g = Λ on [1, N]; S and I unchanged"]
  T265["V265 determinant-to-RH bridge (conditional, no node):<br/>TwoWidthBound (OPEN) ⇒ RiemannHypothesis; ∀ε>0: |detBlk x 2| + |detBlk x 4| ≤ C·x^ε; S and I unchanged"]
  T265 -. "proved conditional bridge; TwoWidthBound OPEN" .-> R
  B252["V252 mixed-cell boundary bound (explicit estimate, no node):<br/>‖S − R_M − C_M(s)‖ ≤ Y^(−σ)·env_M(s) for Y ≥ 2M; constant linear in ‖s‖"]
  M251 -->|"finite identities"| B252
  M251["V251 mixed-cell identities (structural, no node):<br/>S = R_M + PP_M + B_M; PP_M = prime powers of M; Möbius unit sieve; λ wheel recursion; Ramanujan–Liouville J_q identity"]
  K247["V247 pair-excess kernel bound (kernel lemma, no node):<br/>|Re second difference of the fixed-zero kernel| ≤ 36 δ² L min(L², u⁻²)"]
  C235["V235 octavian cusp admissibility (structural, no node):<br/>true nearest set + lexmin/lexmax Q; N(x)<½ shell reduction, N(x)=½ boundary tie 2x; w114 tie-free, w42/w64 lexmin with ties; τ = −1"]
  C232 -->|"τ = −1 examples are admissible cusps"| C235
  C229["V229 octavian carry eigenvector (structural, no node):<br/>Im5 = O1512 ⊔ O6048; Σ_u Ψ(u·c) = 40Ψ(c) for every N(c) = 5; defect −8000Ψ"]
  C232["V232 octavian carry sharp bound (structural, no node):<br/>τ(PR w) ≥ −1 for α ≠ 0, = −1 ⇔ Z = 0; sharp at w114; τ_L(w) = −τ_R(Jw) ≤ 1"]
  C231["V231 three-digit octavian carry (structural, no node):<br/>−Φ(A a(A b A c)) = N(b)·N([a,b,c]) ≥ 0; other bracketing +; length 3 only"]
  C228["V228 octavian product blindness (structural, no node):<br/>polar(a(bw),w) = polar((ab)w,w) = 2(ab)₀N(w); |shell 1| = 240; Σ polar(r,conj(st))⁸ = 35942400"]
  C224["V224 octavian page quadratic (structural, no node):<br/>u² = T·u − n, T = c₀ ∈ ℤ, 4|Im u|² = 4n − T²"]
  C213["V213 polylog-window WALL, not progress:<br/>abs(mixedGate − c_id·G) ≤ M+η on 2≤X≤(log t)^a, t≥T"]
  L -->|"V176 remainder bound with V175 constant M"| C213
  C199 -->|"uniform polylog off-profile decay"| C213
  C201 -->|"c_id < 0 orientation"| C213
  C213 -. "WALL: on polylog windows this lower bound is equivalent to the signed G bound; V213 supplies neither" .-> N
  C213 -. "WALL: same window equivalence; not progress on the signed bound" .-> S
  C212["V212 content-coprime whole-profile obstruction;<br/>knownPlane or even-e scaled norm-one; odd e knownPlane"]
  C211 -->|"content descent, residual profile and physical scaling"| C212
  C210 -->|"primitive coprime whole-profile confinement"| C212
  C212 -. "even-e norm-one alternative and weighted bound remain open" .-> N
  C211["V211 original prime-power content shells;<br/>all primes and norm-one residuals; exact multiplicities"]
  H -->|"V171 original coefficient-shell equivalence"| C211
  B -->|"physical k/12 and positive-scaling maps"| C211
  C -->|"original signed-history normalization"| C211
  C211 -. "complete original weighted bound remains open" .-> N
  C210["V210 original coprime scalar exclusion;<br/>positive same-plane iff; scoped first-profile support"]
  C205 -->|"whole-sphere sign criterion and physical shell bridge"| C210
  C208 -->|"nontrivial signs; p!=2,3 and prime-power scope"| C210
  C209 -->|"all-positive real fiber classification"| C210
  C210 -. "complete original weighted bound remains open" .-> N
  C209["V209 actual all-positive fibers at positive real norms;<br/>nonzero scalar or common one of four planes"]
  C205 -->|"actual linkedTransport and polarized CM entries"| C209
  C209 -. "V210 supplies scoped arithmetic; full weighted bound remains open" .-> N
  C208["V208 all three nontrivial linked signs; p!=2,3;<br/>p-local primitive coprime partner forces four planes"]
  C205 -->|"actual linked signs and physical-shell bridge"| C208
  C206 -->|"prime-power arithmetic and (-,+,-) endpoint"| C208
  C207 -->|"(+,-,-) endpoint for common corollary"| C208
  C208 -. "V210 closes all-positive; exceptions and weighted bound remain open" .-> N
  C207["V207 specified (+,-,-) sign; p!=2,3;<br/>p-local primitive coprime partner forces four planes"]
  C205 -->|"full linked signs and actual physical-shell bridge"| C207
  C206 -->|"prime-power block divisibility and known planes"| C207
  C207 -. "V208-V210 close remaining signs; exceptions and weighted bound remain" .-> N
  C206["V206 specified (-,+,-) sign;<br/>primitive-at-p coprime partner forces four planes"]
  C205 -->|"actual CM transport and original lattice arithmetic"| C206
  C206 -. "V207-V210 close other signs; weighted bound remains open" .-> N
  C205["V205 rational cross-norm linked signs;<br/>necessary nontrivial-sign support of both lifts"]
  E -->|"real kernel rigidity and rational radical descent"| C205
  B -->|"actual whole-sphere and physical k/12 bridge"| C205
  C205 -. "support necessity; signed weighted sum still open" .-> N
  C204["V204 actual ratio-five family;<br/>18/90 nonidentity all-height clock collision"]
  B -->|"actual shells and physical k/12 sphere maps"| C204
  C204 -. "profile coupling; signed weighted sum still open" .-> N
  C203["V203 actual uncarried-shell ratio;<br/>joint large-n/polylog-height phase lock"]
  J -->|"inverse-n coefficient residual"| C203
  C199 -->|"actual complement and window bounds"| C203
  C201 -->|"negative baseline denominator"| C203
  L -->|"literal uncarried-shell decomposition"| C203
  C203 -. "original carrier and signed sum still need control" .-> N
  C202["V202 polynomial obstruction:<br/>complete norm2 words vs real-weighted norm4 singles"]
  H -->|"complete integer-frame selector"| C202
  C -->|"literal actual ordered return maps"| C202
  A[Subdimension signs, root filters, exact cuts and ascent]
  B[Actual complete shells and same-height return]
  A --> P[All-degree rectangular reader and bounded P−G comparison]
  B --> C[V158 complete signed history coefficient]
  C --> D[V159 symbolic baseline plus independent residual]
  D --> C201[V201 original baseline c_id ≤ −5/168 < 0]
  E -->|"actual sufficient and necessary profile tests"| C201
  H -->|"complete shell coverage and kernel counts"| C201
  E[Field-unit/Galois structure and actual admission] --> F[Rank, finite coordinate cover and ordered pair count]
  F --> G[V170 signed residual bound]
  H[Integer-frame shells and four-square arithmetic] --> J[V174 cubic shell growth and inverse-n residual decay]
  G --> J
  D --> J
  J --> K[V175 original-weight bounded arithmetic correction]
  B --> L[V176 complete mixed phase reader identity]
  K --> L
  L --> C177[V177 actual outer-correlation transport]
  C177 --> C178[V178 exact full/complementary normalized sums]
  C178 --> C179[V179 exact actual total-log and physical phase]
  C179 --> C180[V180 exact composite polynomials and sphere restrictions]
  C180 --> C181[V181 exact cross-gradient and nonzero-locus differential]
  C181 --> C182[V182 actual composite rigidity and nonzero-polynomial complement]
  C182 --> C183[V183 exact integer normalization and coefficient lower bound]
  C183 --> C184[V184 uniform actual composite sphere sublevel bound]
  C181 --> C185[V185 profile zeros, radial identity and phase differential on C≠0]
  C184 --> C186[V186 null C-zero set and AE nonzero ambient phase derivative]
  C185 --> C186
  C184 --> C187[V187 smooth actual composite localization and uniform error]
  C185 --> C187
  C187 --> C188[V188 smooth radial-orthogonal escape and exact directional identity]
  C181 --> C188
  C185 --> C188
  C188 --> C189[V189 smooth ordered amplitudes and exact product-rule derivative]
  C181 --> C189
  C187 --> C189
  C189 --> C190[V190 ordered frame and all-point composite divergence identity]
  C188 --> C190
  C187 --> C190
  C190 --> C191[V191 actual sphere integration and explicit finite-cost correlation bound]
  C189 --> C191
  C187 --> C191
  SC[Actual smooth cutoff and exact quotient identities] --> C192[V192 universal scalar quotient and weighted derivative bounds]
  C192 --> C193[V193 exact radial derivative and one bound over all positive scales and vectors]
  C180 --> C194[V194 one uniform bound for actual profiles and first/second derivatives]
  C194 --> C195[V195 one uniform bound for actual cross-gradient and first derivative]
  C181 --> C195
  C195 --> C196[V196 uniform K/epsilon² bounds for actual E and first derivative]
  C193 --> C196
  C188 --> C196
  C196 --> C197[V197 uniform original composite integral cost K/epsilon²]
  C191 --> C197
  C197 --> C198[V198 uniform original off-profile correlation decay]
  C191 --> C198
  C198 --> C199[V199 original off-profile gate bound and uniform polylog smallness]
  C178 --> C199
  K -->|"original-weight majorant"| C199
  B -->|"actual quartic shell growth"| C199
  C198 -->|"exact preserving-unit and pair-integral bridge"| U[V200 original H−G uniform transfer]
  C199 -->|"proved window helper"| U
  B -->|"original amplitude and weighted discrepancy"| U
  U -. "independent signed input needed" .-> M[OPEN: signed-height mechanism]
  M -.-> N[OPEN: independent signed mixed-reader lower bound]
  C201 -. "negative baseline fixes orientation only" .-> N
  L -. "exact identity needs independent signed input" .-> N
  P -.-> N
  N -. "H-bound route" .-> T[Independent H bound AND uniform transfer]
  U -.-> T
  T --> S[Required signed moving-height bound for G]
  N -. "direct G or proved P/reader comparison" .-> S
  S --> R[RH, if the exact implication is proved]
  I[OPEN: exact moving-height implication or an existing interface premise] --> R
  classDef proved fill:#e4f4e9,stroke:#267442,color:#102f1a;
  classDef open fill:#fff1d5,stroke:#ab6b00,color:#452a00;
  class A,B,P,C,D,E,F,G,H,J,K,L,C177,C178,C179,C180,C181,C182,C183,C184,C185,C186,C187,C188,C189,C190,C191,SC,C192,C193,C194,C195,C196,C197,C198,C199,U,C201,C202,C203,C204,C205,C206,C207,C208,C209,C210,C211,C212,C213 proved;
  class M,N,T,S,I,R open;
```

V202 is a scoped polynomial-observable side branch. It does not supply natural-clock or integrated-reader noncollapse, a signed mixed-reader lower bound or an RH implication. Retain literal word history, associator defects and the K D_n commutator contribution in the next independent signed-law discovery.

Green nodes are proved **at their stated scopes**. Dashed arrows need a new
mathematical supplier. Alternative routes need not all be completed; no graph
edge supplies an absent hypothesis.

| Preserved layer | Proved scope and boundary |
| --- | --- |
| Signs and ascent | All positive root degrees, exact residue fibers/cuts, opposite signs, carry/refinement and restored height. Counting level 1/d differs from branch real part 1/(2d). Root level 24 is not automatically conductor 24. |
| Actual algebra and history | Octavian/field products, associator signs, 24-root Moufang loop and scoped energy locks; ordered memory and quadratic state. These do not give a weighted prime-sum bound. |
| Height and readers | V115–119 actual complete-shell return and same-height identities, original weights and finite pair/escape estimates. V120–122 all-degree rectangular reader and constant-error comparison. V200 proves original H−G transfer through the exact preserving-unit/pair bridge. |
| Structural branches | V133–157 include balanced, generic, boundary, negative-Galois, identity-locus and rational-slice results with exact hypotheses. V149–151 give the universal profile criterion and field-unit/Galois representation. These do not automatically classify every arithmetic shell. |
| Count and arithmetic | V158–170 retain both signs, ordered pairs, symbolic baseline, admission, rank, finite cover and fixed-outer count. V171–174 give actual frame/arithmetic injections, cubic growth and one C/n residual bound. |
| Current endpoint | V175 bounds the original-weight arithmetic correction. V176 retains the exact mixed-reader identity. V199 now controls its independently defined off-profile complement uniformly in every polylog cutoff window. V200 proves original H−G transfer at both signs of height. V201 proves original c_id≤−5/168<0; the independent signed reader lower bound remains open. |
| Outer correlation | V177 proves actual originalMap measure preservation and the positive/negative V176 correlation reductions to independently defined shell-3/shell-2 outer integrals. Every positive shell, real height, ordered factor and zero stratum is retained. No finite-average identity or quantitative bound follows from this unit alone. [Proof/review](../research/candidates/v177-outer-correlation/RELEASE.md). |
| Exact normalized sums | V178 independently defines complex phase sums and the whole-sphere complement at each outer index/ordered return pair. Exact multiplicity and normalization give shell-3 minus shell-2 averages for all n≥1 and real t, retaining the carrier only in mixedShell. No quantitative bound. [Proof/review](../research/candidates/v178-outer-averages/RELEASE.md). |
| Composite phase | V179 proves the actual integrand equals exp(I*t*phase), phase=(log Q(y)−log Q(Ty))/8, with T=R_j∘R_i∘A_b. Its independent correlation is the exact phase integral, with physical k/12 restriction and totalized zero norms. No empirical premise, nonvanishing assumption or quantitative bound. [Proof/review](../research/candidates/v179-composite-phase/RELEASE.md). |
| Composite polynomials | V180 independently represents the input and normalized composite field norms. Universal evaluation, homogeneous degree eight, degree ≤8 and exact physical/orthonormal restrictions include zero profiles and every positive shell. Both inverse norm factors and literal order remain. No nonvanishing, coefficient gap or quantitative bound. [Proof/review](../research/candidates/v180-composite-polynomial/RELEASE.md). |
| Composite differential | V181 proves the actual orthonormal C=P*dQ−Q*dP, homogeneous15/degree≤15, evaluated covector/vector identities and dφ=C/(8PQ) where P,Q≠0. The Euclidean phase is physicalCompositePhase composed with unweigh; all positive-shell sphere function restrictions are exact. No tangent derivative, AE nonvanishing or quantitative bound. [Proof/review](../research/candidates/v181-composite-differential/RELEASE.md). |
| Composite rigidity | V182 proves P=Q iff all C_r vanish identically iff V158 whole-sphere profile agreement, for every actual positive outer/return shell. The complement has a nonzero coordinate polynomial. Exact sphere maximum-one normalization fixes the proportionality scalar; zero inputs are retained. No pointwise/AE nonvanishing, coefficient gap or height bound. [Proof/review](../research/candidates/v182-composite-rigidity/RELEASE.md). |
| Composite coefficient separation | V183 proves D=(12^4*m*n)^8, exact integer and metric identities, and a coefficient of magnitude at least (6^16*D)⁻¹ for every actual whole-sphere nonmatch with m,n≥1. Both inverse norms and all physical k/12 factors are retained. No sphere sublevel, decay or height estimate. [Proof/review](../research/candidates/v183-composite-separation/RELEASE.md). |
| Composite sphere sublevel | V184 proves one K>0, uniform over all positive m,n and actual whole-profile nonmatches: sphere measure of ‖C‖≤ε is at most K*(m^8*n^8*ε)^(1/3840), for every ε>0. Exact signed charts and the original probability measure are retained. No tangent, AE, phase-decay or height assertion. [Proof/review](../research/candidates/v184-composite-sphere-sublevel/RELEASE.md). |
| Composite phase regularity | V185 proves actual P,Q≥0, profile-zero⇒C=0, C≠0⇒P,Q>0, the polynomial Euler identity and inner(v,C)=0, and the ambient phase differential C/(8PQ) on C≠0. Generic real parameters and exact positive-shell sphere endpoints retain original order/normalization. C≠0 is sufficient, not necessary; V181 covers regular stationary points too. No AE, manifold derivative or decay bound. [Proof/review](../research/candidates/v185-composite-phase-regularity/RELEASE.md). |
| Composite AE nonstationarity | V186 proves the actual off-profile C-zero set has sphere measure zero, using V184’s exact positive-exponent limit. AE, C and G=C/(8PQ) and its covector are nonzero; P,Q>0, the exact ambient phase derivative is innerSL G, and inner(y,G)=0. All-triple profile positivity is reused transport. No manifold derivative, decay or height bound. [Proof/review](../research/candidates/v186-composite-ae-nonstationarity/RELEASE.md). |
| Composite smooth localization | V187 proves the exact C-cutoff and localized positive phase exponential are globally smooth through profile zeros. An independent actual sphere integral has all-triple error at most measure{‖C‖≤2ε}; off whole-profile matches, one K bounds it by K*(m^8*n^8*(2ε))^(1/3840), for all ε>0 and real t. Original order, normalization and measure remain. No decay in t. [Proof/review](../research/candidates/v187-composite-phase-localization/RELEASE.md). |
| Composite smooth escape | V188 independently defines E=(8PQ/ε²)*phaseScalarQuotient(‖C‖²/ε²) • C, globally smooth and radial-orthogonal. For ε>0 it vanishes locally near C-zero/profile-zero points. On P,Q≠0, the exact ambient Dphi(E)=chi, including stationary C=0. Exact actual sphere profiles/order are retained; no nonmatch/AE premise or decay claim. [Proof/review](../research/candidates/v188-composite-phase-escape/RELEASE.md). |
| Composite rotation amplitudes | V189 independently defines a_rs=(v_r E_s−v_s E_r)/2 and B_rs=a_rs exp(+I t phi), for every ordered r,s. Global smoothness, local vanishing and zero full derivatives hold at C/profile zeros for ε>0 and all real t. The exact product rule on P,Q≠0 retains stationary C=0, physical sphere profiles/order and the original integrand. No additional cutoff, frame sum, IBP or decay claim. [Proof/review](../research/candidates/v189-composite-escape-oscillation/RELEASE.md). |
| Composite frame and divergence | V190 proves sum a_rs X_rs=E with every ordered pair and the exact half, and sum a_rs Dphi[X_rs]=chi on explicit nonzero P,Q. Independently defined D=sum Da_rs[X_rs] is continuous. For ε>0 and every real t, the pointwise sphere identity sum tangentDeriv B=exp(+I t phi) D+I t localizedCompositeOscillation includes all profile-zero strata. Physical restrictions and original integrand remain; no integration, cost or decay claim. [Proof/review](../research/candidates/v190-composite-rotation-divergence/RELEASE.md). |
| Composite integration and finite cost | V191 proves integrability through zeros and the exact original-sphere integration identity. The integrand abs(D) is integrable; its integral defines a finite nonnegative cost. For every ε>0 and real t, abs(t)·norm(localized correlation)≤cost. For t≠0, the original correlation is bounded by localization-error measure+cost/abs(t); outside whole-profile matches, one K gives K·(m^8 n^8 2ε)^(1/3840)+cost/abs(t). V197–198 supply uniform composite cost and correlation decay. [Proof/review](../research/candidates/v191-composite-integration/RELEASE.md). |
| Scalar quotient bounds | V192 proves abs(g)≤1 and one B>0 bounding abs(u·deriv(g)(u)) for every real u, together with deriv(chi)=g+u·deriv(g). Zero, both thresholds and tail are included. This supplies V193; V194 separately supplies actual profile derivatives. V197–198 supply uniform composite cost and correlation decay. [Proof/review](../research/candidates/v192-scalar-quotient-bounds/RELEASE.md). |
| Radial derivative bound | V193 independently defines R_epsilon(v)=g(norm(v)^2/epsilon^2) smul v on actual ClockEuclidean. Actual smoothness and the exact derivative give one K>0 before every epsilon>0 and every vector, bounding the derivative operator norm. Zero, thresholds and tail are included; V194 separately supplies actual profile derivatives; V197–198 supply uniform composite cost and correlation decay. [Proof/review](../research/candidates/v193-radial-regularizer/RELEASE.md). |
| Uniform actual profile derivatives | V194 proves P=Q∘U for the literal normalized collision isometry and transports both derivative slots. One L>0 bounds P,Q values and first/second ambient operator derivatives before all positive shells, ordered triples and the closed unit ball, with an explicit original-sphere endpoint. Profile zeros and matches are included. V195 supplies C/DC; V197–198 supply uniform composite cost and correlation decay. [Proof/review](../research/candidates/v194-actual-profile-jets/RELEASE.md). |
| Uniform actual cross-gradient bounds | V195 proves one positive bound for the exact V181 cross-gradient vector C and its first ambient derivative before all positive shells, ordered triples and original sphere points. Zeros and profile matches are included. Exact V181 covector/vector identification and V194 profile jets supply the product-rule bound. V196 supplies E/DE; V197 supplies the original frame/divergence and uniform integral-cost bounds. [Proof/review](../research/candidates/v195-cross-gradient-bounds/RELEASE.md). |
| Uniform actual escape-field bounds | V196 proves one K>0 bounding the exact V188 escape field E and its first ambient derivative by K/epsilon² before all positive actual shells, ordered triples, every epsilon>0 and original sphere points. Profile zeros, stationary C and matches are included. The identity E=(8PQ/epsilon²) smul R_epsilon(C) is proved for the original field; smoothness and norm transport are discharged. V197 supplies the original frame/divergence and uniform integral-cost bounds. [Proof/review](../research/candidates/v196-escape-field-bounds/RELEASE.md). |
| Uniform original composite escape cost | V197 proves one K>0 bounding the unchanged V191 compositeEscapeCost by K/epsilon² before all positive actual shells, ordered triples and every epsilon>0. The original sphere integral, ordered-half coefficients and all 64 divergence terms are retained; profile zeros, stationary C and matches are included. The universal constant is 256 times V196’s constant, from exact coefficient/tangent norm bounds and original probability integration. V198 supplies exact cutoff optimization and correlation decay. [Proof/review](../research/candidates/v197-uniform-escape-cost/RELEASE.md). |
| Uniform original off-profile correlation decay | V198 proves one C>0 before all positive actual shells, ordered triples with whole-profile nonmatch and every nonzero real t, bounding the unchanged original outerCorrelation norm by C*(m^16*n^16/abs(t))^(1/7681). The requested abs(t)>=1 corollary is explicit. Pointwise profile zeros and stationary points remain in the full original sphere integral. Exact cutoff balancing gives C=C_loc*2^(1/3840)+K_cost from V191 and V197. V199 supplies weighted-gate control; V200 supplies original transfer; independent signed height remains open. [Proof/review](../research/candidates/v198-correlation-decay/RELEASE.md). |
| Original weighted off-profile gate control | V199 proves one C>0 before all X>=2 and abs(t)>=1 with abs(V176.offProfileGate X t)<=C*X^5*(X^16/abs(t))^(1/7681). For every a,eta>0, a T>1 works for all t>=T and 2<=X<=(log t)^a, with absolute gate<=eta. Original weights, every prime power, floor/taper, carrier, both signs and complete ordered returns are retained. Exact outer normalization leaves r_n/L_n; quartic growth and the original weight/n majorant give X^5. The actual gate discharges the generic envelope premise. V200 supplies original transfer; independent signed control remains open. [Proof/review](../research/candidates/v199-off-profile-gate/RELEASE.md). |
| Original H-G uniform transfer | V200 proves one C>0 before all X>=2 and abs(t)>=1 with abs(actualReturnGate X t-originalMangoldtGate X t)<=C*X^5*(X^16/abs(t))^(1/7681). For every a,eta>0, one T>1 controls every abs(t)>=T and 2<=X<=(log(abs(t)))^a, giving absolute discrepancy<=eta. The positive-height window is also explicit. Original weights, every prime power, floor/taper, physical scaling, full sphere, ordered pairs and normalization remain. Exact physical unit and preserving-outer integral identification supply actual pair decay from V198; the original amplitude discrepancy retains its factor1/2. V199 window helper is instantiated with the proved actual difference. Independent signed control and RH implication remain open. [Proof/review](../research/candidates/v200-original-transfer/RELEASE.md). |
| Polylog-window equivalence wall | Scoped WALL, not progress on the signed bound. One M>=0 (the V176/V175 remainder constant) precedes every a>0 and eta>0, each with T>1: abs(mixedGate X t − c_id*G(X,t))<=M+eta for every t>=T and 2<=X<=(log t)^a. With V201 c_id<0 and the same M,T, a window lower bound −L(t)<=mixedGate gives G<=(L(t)+M+eta)/(−c_id), and a window bound G<=U(t) gives c_id*U(t)−(M+eta)<=mixedGate. Neither bound is supplied; positive heights only; original weights, floor, taper, every prime power and carrier unchanged. [Proof/review](../research/candidates/v213-window-wall/RELEASE.md). |
| Content-coprime whole-profile obstruction | Every prime p!=2,3, every exponent e including 0 and m>=1 coprime to p^e; original i:ShellIndex(p^e) without a p-unit premise and j:ShellIndex m without primitivity or prime-power premise. Whole-ClockSphere profile equality gives V206.knownPlane of the physical k/12 lift of i, or e even and i=(p:Int)^(e/2)•u for some u:ShellIndex 1; odd e gives knownPlane. V211 content descent plus V210 primitive confinement on the positive-exponent residual; the even-e norm-one alternative stays explicit. Necessary first-lift support only; no partner classification, weighted estimate or RH implication. [Proof/review](../research/candidates/v212-content-coprime/RELEASE.md). |
| Original prime-power content shells | Every prime, including 2 and 3, and every exponent, including 0. For original c with latticeN c=p^e, unique content c=(p^r)•d with 2r<=e and a p-unit residual of norm p^(e-2r); complete finite shell equivalence retains norm one and every multiplicity. Literal physical k/12 scaling, entire normalized shell maps and whole-sphere profiles agree. Exact cardinality, additive test sums and same-shell ordered-pair reindexing retain original signedHistoryCoefficient normalization and fullProfileMatch at p^e. No support classification, weighted estimate or RH implication. [Proof/review](../research/candidates/v211-content-shells/RELEASE.md). |
| Actual coprime scalar exclusion and scoped profile support | Rational-coordinate scalar and original octB coefficient bridges. Any prime p dividing n, coprime n,m and an original first p-unit coefficient exclude proportional actual k/12 lifts; no small-prime exclusion, prime-power or partner-primitivity premise is needed. At positive norms, all-positive linkedTransport iff a shared one of the four planes. All-four-sign and whole-ClockSphere profile equality imply only first-lift knownPlane under p!=2,3,n=p^e>=5,m>=1 and the original p-unit witness. No full-profile sufficiency, general partner classification, weighted signed bound or RH implication. [Proof/review](../research/candidates/v210-coprime-scalars/RELEASE.md). |
| Actual all-positive real fiber classification | Arbitrary real x,y with positive actual normSq. Full V205 linkedTransport true true at scales normSq x,normSq y iff y=c*x for some nonzero real c or both vectors lie in a common plane (0,7),(1,5),(2,4),(3,6). Actual 24 cross-plane and 4 block-norm recovery identities, generic feature fibers and both converses retain zero-coordinate and support degeneracies. V210 supplies the rational-scalar and actual-shell arithmetic specialization. The weighted signed bound and RH implication remain open. [Proof/review](../research/candidates/v209-positive-fibers/RELEASE.md). |
| Nontrivial-sign primitive coprime obstruction | Prime p!=2,3, n=p^e≥5, m≥1 coprime n; actual full shells, physical k/12 and original witness with some c_k not divisible by p. Exact V205 linkedTransport false false gives the (-,-,+) endpoint. V206/V207 and it give the common theorem under explicit s2=false or s3=false. Both conclude V206.knownPlane: (0,7), (3,6), (1,5) or (2,4). Mmp A recovers 2*c; B recovers 6*c. No partner primitivity or prime-power restriction. No all-positive, support sufficiency, identity-profile, exceptional-prime, imprimitive or signed-sum claim. [Proof/review](../research/candidates/v208-mmp-coprime/RELEASE.md). |
| Pmm primitive coprime obstruction | Prime p!=2,3, n=p^e≥5, m≥1 coprime n; actual full shells, physical k/12 and original coefficient witness with some c_k not divisible by p. Exact V205 linkedTransport true false, the (+,-,-) sign, forces V206.knownPlane: (0,7), (3,6), (1,5) or (2,4). A recovers 3*c; B recovers 2*c. No partner primitivity or prime-power restriction, support sufficiency, identity-profile, p=2/3, imprimitive, all-sign or signed-sum claim. [Proof/review](../research/candidates/v207-remaining-signs/RELEASE.md). |
| Primitive coprime obstruction | Odd prime p, n=p^e≥5, m≥1 coprime n; actual shells and an original coefficient of the first lift not divisible by p. Specified (-,+,-) full CM transport forces support in (0,7), (3,6), (1,5) or (2,4). No partner primitivity, identity-profile corollary, other-sign or signed-sum claim. [Proof/review](../research/candidates/v206-profile-realization/RELEASE.md). |
| Actual cross-norm linked signs and support | For rational coordinate vectors of arbitrary positive norm, full-profile equality iff one uniform scaled linked CM pattern; each specified nontrivial sign forces both lifts into its complementary four-coordinate support pair. Actual whole-sphere ShellIndex endpoint retains k/12. All-positive case unrestricted; necessity is not sufficient realization. [Proof/review](../research/candidates/v205-supported-couplings/RELEASE.md). |
| Actual ratio-five cross-shell profile family | Universal real-parameter full profiles and explicit field-multiplier/involution transport; actual shell18/shell90 nonidentity witnesses with value49/81 at sphereOne and equal sphereClock at every real height. Ratio5 is outside rational squareclasses {1,2,3,6}; no distinct-prime, coprime or full-shell signed law. EF necessity/parity and coprime first-moment/clock screens remain external/paper evidence. [Proof/review](../research/candidates/v204-cross-shell-laws/RELEASE.md). |
| Actual uncarried-shell ratio and phase lock | Z=carrier^-1*mixedShell; uniform relative complex error and one joint large-n/polylog-abs(t) window; Re Z<=-5/336 and norm Z>=5/336. Explicit V174/V199/V201 corollary, with original carrier and signed gate obligation retained. The insertion/H-fixed polynomial screens remain external/paper and determine no actual complex-clock expectation. [Proof/review](../research/candidates/v203-universal-signed-laws/RELEASE.md). |
| Prime-square polynomial operator noncollapse | Complete positive norm2 ordered sum and card^-2 probability average cannot equal arbitrary real-weighted norm4 single operators on all coordinate polynomials and sphere inputs. A nonnegative separator has degree at most22; no natural-clock or integrated-reader endpoint follows. [Proof/review](../research/candidates/v202-signed-source-discovery/RELEASE.md). |
| Actual baseline orientation | V201 proves unchanged c_id≤−5/168<0, with complete shell sizes2160/6720 and one-sided filter bounds252/584. No exact preserving population or signed-height bound follows. [Proof/review](../research/candidates/v201-baseline-orientation/RELEASE.md). |

Here the “averages” are exact finite sums over every indexed shell member,
divided by exact shell cardinalities. No sampled means or statistical estimates
are proof premises.

For every real X,t, the exact current identity is

    mixedGate(X,t) = c_id * G(X,t) + residualGate(X,t) + offProfileGate(X,t).

The phase **integrand** has norm one. Full-profile agreement gives correlation
one; no such assertion is made for arbitrary off-profile integrals. V201
proves original c_id≤−5/168<0 using sufficient shell2 count252 and necessary
shell3 count584 on complete shells2160/6720. Exact preserving counts280/548
and c_id=−727/15120 remain external guidance, not Lean conclusions.

**Open target:** For every a>0, there are D_a>=0 and T_a>1 before every t>=T_a and 2<=X<=(log t)^a such that mixedGate X t >= c_id*(1/2*log(t/(2*pi)))-D_a.

The V176 identity, V175 residual bound M, V199 eventual abs(offProfileGate)<=1, and V201 c_id<0 would convert this independent lower bound into G<=1/2*log(t/(2*pi))+(D_a+M+1)/(-c_id); V200 transfers it to H. The lower bound itself and the exact growing-height RH implication remain open.

With every prime power retained,

    w_n(X) = Λ(n)/√n * (1 − log(n)/log(X))
    G(X,t) = Σ_{2≤n≤⌊X⌋} w_n(X) cos(t log(n))
    H(X,t) = Σ_{2≤n≤⌊X⌋} w_n(X) [A_n(t)/L_n] cos(t log(n)).

| RH duty | Status and scope |
| --- | --- |
| Uniform transfer — proved V200 | For every a,η>0, eventually at every absolute height and 2≤X≤(log(abs(t)))^a, abs(H−G)≤η. This does not bound the signed value of H or G. |
| Independent signed mixed-reader lower bound — open | For every a>0, there are D_a>=0 and T_a>1 before every t>=T_a and 2<=X<=(log t)^a such that mixedGate X t >= c_id*(1/2*log(t/(2*pi)))-D_a. This requires a new law on full original JointHistory correlations. |
| Independent signed bound | For every a>0, eventually H(X,t)≤½log(t/(2π))+C_a throughout the same window, or an independently proved corresponding G/P bound using its exact comparison. |
| RH implication | Prove this precise moving-height G-bound implies actual RH, or supply the distinct premise of an already verified RH interface. |

The existing interfaces are: fixed-height compensated all-cutoff Mellin bounds
⇒ RH; zero-wise half-clock mirror equality ⇔ RH; all-window zero-count
heightDefect<2 ⇒ RH plus simplicity. Their inputs remain distinct and open.

**V213 wall; coefficient side; deferred queue.** V213 is a scoped wall, not progress on the signed bound: on every polylog window the open independent mixed-reader lower bound and the signed upper bound for G are equivalent up to M+eta, and V213 supplies neither. V202–V212 refine only the coefficient side of mixedGate = c_id*G + residualGate + offProfileGate, which cannot close the parent obligation actual_mixedGate_independent_polylog_lower_bound. The previously queued actual_coprime_profile_partner_density is deferred and disconnected: the coefficient (signedHistoryCoefficient) compares only same-shell pairs i,j:ShellIndex n, and every matched lift has its conjugate partner, so a coprime cross-shell partner density bounds no term of that decomposition. The deferral and the coefficient-side finding are the V213 coordinator gate (paper composition of Lean-verified facts), not new Lean theorems.

**Next:** [Actual composite endpoint coefficients; independent signed law remains open](../research/current/NEXT_TASK.md).
The V213 wall shows node M equals the signed G bound on polylog windows, and the harmonic-Hecke long-shell class is a scoped negative; the owner chooses between a new nonlinear signed input (A) and the exact gate=>RH implication (B). Nothing launches.

**V306 Stage A (2026-11-09): SC1 conditional endpoint, lean_conditional.** [SC1Endpoint.lean](../research/candidates/v306-sc1-endpoint/SC1Endpoint.lean) (independent review PASS at scope: [REVIEW.md](../research/candidates/v306-sc1-endpoint/review/REVIEW.md)) proves the exact finite Abel identity for the V298 block reader and the conditional endpoint: SC1 sigma (one shared affine-in-log fit per block, one flip of the kernel difference, x^(1/2+eps) one-sided control of the fitted block-relative Chebyshev error on head, tail and terminal value) together with terminal kernel positivity 0 < ktilde x w N (every real x >= 256, w in {2,4}) implies the V305 premise with constant 5*M0*C, hence Mathlib RH via V305. SC1 is sufficient, not shown necessary, and remains OPEN; terminal positivity and the one-flip fact are Stage B obligations. Axioms exactly propext, Classical.choice, Quot.sound. No RH node moves.

**V306 Stage B (2026-11-09): kernel one-flip lemma; RH conditional on SC1 alone.** [SC1Flip.lean](../research/candidates/v306-sc1-flip/SC1Flip.lean) (independent review PASS at scope: [REVIEW.md](../research/candidates/v306-sc1-flip/review/REVIEW.md)) proves, for every real x >= 256 and both widths, that the projected kernel is F(log n) with F strictly convex, that both block endpoints of the kernel are positive and that its difference changes sign exactly once (two-point tie allowed), via a finite two-moment sign lemma. Composed with Stage A this gives `riemannHypothesis_of_SC1 : SC1 sigma -> RiemannHypothesis` with SC1 the only hypothesis. SC1 remains OPEN. Axioms exactly propext, Classical.choice, Quot.sound. No RH node moves.

**V306 Stage C (2026-11-09): unconditional prefix transfer; SC1 on the D side and the L side are equivalent.** [SC1Prefix.lean](../research/candidates/v306-sc1-prefix/SC1Prefix.lean) (independent review PASS at scope: [REVIEW.md](../research/candidates/v306-sc1-prefix/review/REVIEW.md)) proves for every real x >= 256, both widths and every block prefix that the combined fitted prefix of f + ell_x is bounded by 40 sqrt x (1 + log 4x), unconditionally, and derives `SC1_L_iff_SC1`. This locates the open estimate equally in the primes below 4 sqrt x against the explicit lower-column weights; it proves neither side. Axioms exactly propext, Classical.choice, Quot.sound. No RH node moves.

**V307 (2026-11-09): exact transfer identities, structural.** [Four modules](../research/candidates/v307-transfer-identities/) (independent review PASS at scope: [REVIEW.md](../research/candidates/v307-transfer-identities/review/REVIEW.md)) record the exact identities used to analyse the open premise: the lower-column sum as a positive-weight sum of Moebius-tail columns, the kernel dilation identity, the block bijection and moment transfer under Dirichlet convolution, and h = eta P with the parity deficit in [0, 2P]. No estimate, no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V308 (2026-11-09): face-free column identities, renormalization and bounds, structural.** [Two modules](../research/candidates/v308-column-identities/) (independent review PASS at scope: [REVIEW.md](../research/candidates/v308-column-identities/review/REVIEW.md)) record the exact identity D = Sum_d h(d) G(d) with G the positive-weighted kernel column reader, the dense/sparse split (dense = D + L, V298-bounded; sparse = minus the lower-column sum), the renormalized identity (1 - a) D = a Dtilde(Lambda*R) + a M3 Dtilde(r) + Dtilde(h*g), and the dense, per-column and r-tail bounds. The open premise is thereby a Moebius sum against the dilated column reader. No estimate, no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V309 (2026-11-09): Moebius rows and Meissel-Bezout bilinear compression, structural.** [MeisselRows.lean](../research/candidates/v309-meissel-rows/MeisselRows.lean) (independent review PASS at scope: [REVIEW.md](../research/candidates/v309-meissel-rows/review/REVIEW.md)) records the Moebius-row form of the sparse column sum, a generic finite Meissel identity, the Meissel-Bezout bilinear compression of each row to Moebius support of order sqrt x, and the 39 C0 (1 + log 4x) transfer between the reader and the small-index row head. The open premise is thereby, per epsilon, a one-sided bound on an explicit bilinear Moebius form. No estimate, no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V310 (2026-11-13): octavian non-principal intersections, norms (3, 401), structural.** [V305Nonprincipal.lean](../research/candidates/v310-octavian-nonprincipal/V305Nonprincipal.lean) with [V305Native.lean](../research/candidates/v310-octavian-nonprincipal/V305Native.lean), [V305Containment.lean](../research/candidates/v310-octavian-nonprincipal/V305Containment.lean) and [V305AdditiveIndex.lean](../research/candidates/v310-octavian-nonprincipal/V305AdditiveIndex.lean) (independent review PASS at the intended native endpoint scope: [REVIEW.md](../research/candidates/v310-octavian-nonprincipal/review/REVIEW.md)) proves, on the existing native `latticeProduct` and `latticeN` and for every native x including 0, that the intersections of the one-sided additive sublattices generated by the literal norm-3 and norm-401 elements are not of the form L x or R x in the four stated orientations, with the physical right-right identification, the noncontainment endpoint at norm 1203, image index d^4 for positive norm d, and index 1203^4, finiteness and joint-reduction surjectivity for all four intersections. Structural native result; no signed estimate, no V305 premise, no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V311 (2026-11-13): octavian non-principal intersection, literal norms (2, 3), right-right, structural.** [V311Nonprincipal.lean](../research/candidates/v311-octavian-nonprincipal-2-3/V311Nonprincipal.lean) with [V311Local.lean](../research/candidates/v311-octavian-nonprincipal-2-3/V311Local.lean) and [V311NormSix.lean](../research/candidates/v311-octavian-nonprincipal-2-3/V311NormSix.lean), importing the V310 modules (independent review PASS at the stated endpoint scope: [REVIEW.md](../research/candidates/v311-octavian-nonprincipal-2-3/review/REVIEW.md)) proves, on the existing native `latticeProduct` and `latticeN` and for every native x including 0, that R c2 ⊓ R c3 ≠ R x for the literal norm-2 and norm-3 elements, with the kernel equivalence `literal_KR_iff`, the norm-6 exclusion, index 6^4, finiteness and the exact physical right-right identities. Structural native result; no signed estimate, no V305 premise, no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V312 (2026-11-13): projected kernel convexity and sign zones for the V298 reader, structural.** [V312Convexity.lean](../research/candidates/v312-projected-kernel-convexity/V312Convexity.lean) with [V312SignZones.lean](../research/candidates/v312-projected-kernel-convexity/V312SignZones.lean), [V312Triads.lean](../research/candidates/v312-projected-kernel-convexity/V312Triads.lean) and [V312Audit.lean](../research/candidates/v312-projected-kernel-convexity/V312Audit.lean) (independent review PASS by Codex, report SHA-256 73e99b2f: [REVIEW.md](../research/candidates/v312-projected-kernel-convexity/review/REVIEW.md); build PASS) proves: T1 the kW log-profile is strictly convex on blocks w<=16; T2 the ktilde endpoints are positive for |I|>=3; T3 the (+,-,+) sign zones on nonzero entries, strict for |I|=3; T4 the triad identity G*Dtilde = Σ V_tau^2 kW[tau] Lambda[tau] with positive weights. It does not prove the V305 signed bound; no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V313 (2026-11-13): block and zone bookkeeping for the V298 reader, structural.** [V313OctaveWindows.lean](../research/candidates/v313-block-zone-bookkeeping/V313OctaveWindows.lean) with [V313Zones.lean](../research/candidates/v313-block-zone-bookkeeping/V313Zones.lean), [V313DyadicZones.lean](../research/candidates/v313-block-zone-bookkeeping/V313DyadicZones.lean) and [V313Audit.lean](../research/candidates/v313-block-zone-bookkeeping/V313Audit.lean) (author Codex; independent review PASS by a fresh Claude reviewer, report SHA-256 3a77c1f6: [REVIEW.md](../research/candidates/v313-block-zone-bookkeeping/review/REVIEW.md); Antigravity intended-object check PASS: [AG_INTENDED_OBJECT_CHECK.md](../research/candidates/v313-block-zone-bookkeeping/review/AG_INTENDED_OBJECT_CHECK.md); build PASS) proves: the octave split blk(x,4)=blk(x,2)⊔blk(2x,2) for real x; the harmonic-window identity; zones are intervals (2<=a<=c) with a (14,17) non-contiguity witness; the exact zone coefficient g_z; Dtilde = -Σ_{d>=2} Λ(d)G(d); control = -Dtilde(τ-2) for 1<x; the w=4 three-way partition. It does not prove the V305 signed bound; no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V314 (2026-11-13): projected log-grid summation identity for the V298 reader, structural.** [V314LogProjection.lean](../research/candidates/v314-projected-log-grid-identity/V314LogProjection.lean) with [V314LogSBP.lean](../research/candidates/v314-projected-log-grid-identity/V314LogSBP.lean) and [V314Audit.lean](../research/candidates/v314-projected-log-grid-identity/V314Audit.lean) (author Codex; independent review PASS by a fresh Claude reviewer, report SHA-256 ceb2f4cd: [REVIEW.md](../research/candidates/v314-projected-log-grid-identity/review/REVIEW.md); Antigravity intended-object check PASS, a414f00c: [AG_INTENDED_OBJECT_CHECK.md](../research/candidates/v314-projected-log-grid-identity/review/AG_INTENDED_OBJECT_CHECK.md); build PASS, rebuilt .olean identical to freeze) proves: the unweighted (1, log n) least-squares projection with its two exact moments, uniqueness (card>=2) and the 0/1/2-point cases; for real x>0 and arbitrary g, Dtilde = Σ_{n∈Ico ⌈x⌉ (⌈wx⌉-2)} W_log(n)·F_logperp(n) with both boundary terms exactly zero; W_log>0 for w<=16, card>=3 (from V312 logDet3); the f = Λ-1 specialization; lossless reconstruction of the retained vector. It does not prove the V305 signed bound; no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V315 (2026-11-13): log-grid weight mass and exact signed slack for the V298 reader, structural.** [V315LogMass.lean](../research/candidates/v315-projected-log-grid-mass-slack/V315LogMass.lean) with [V315SignedSlack.lean](../research/candidates/v315-projected-log-grid-mass-slack/V315SignedSlack.lean) and [V315Audit.lean](../research/candidates/v315-projected-log-grid-mass-slack/V315Audit.lean) (author Codex; independent review PASS by a fresh Claude reviewer, report SHA-256 97d3b444: [REVIEW.md](../research/candidates/v315-projected-log-grid-mass-slack/review/REVIEW.md); Antigravity intended-object check PASS, e9daf0c9: [AG_INTENDED_OBJECT_CHECK.md](../research/candidates/v315-projected-log-grid-mass-slack/review/AG_INTENDED_OBJECT_CHECK.md); build PASS) proves: for real x>=256 and w in {2,4}, 0 < S·√x <= w−1 where S is the total V314 log-grid weight; the exact signed slack σ·Dtilde = S·M_σ − Σ W(M_σ − σ·F_logperp) with all data retained (injective record); and the conditional bound σ·Dtilde <= S·G <= (w−1)·G/√x whenever σ·F_logperp <= G and G >= 0 on the interior. It supplies no bound on F_logperp and does not prove the V305 signed bound; no RH node; axioms exactly propext, Classical.choice, Quot.sound.

**V316 (2026-11-13): uniform shadow localization and large-sender equivalence for the V298 reader.**
- Sources: [V316Sawtooth.lean](../research/candidates/v316-uniform-shadow-localization/V316Sawtooth.lean), [V316Shadow.lean](../research/candidates/v316-uniform-shadow-localization/V316Shadow.lean), [V316Split.lean](../research/candidates/v316-uniform-shadow-localization/V316Split.lean), [V316Equivalence.lean](../research/candidates/v316-uniform-shadow-localization/V316Equivalence.lean) and [V316Audit.lean](../research/candidates/v316-uniform-shadow-localization/V316Audit.lean).
- Author: Claude formalizer. Independent review: PASS by a fresh Codex reviewer, with a fresh rebuild whose objects are identical to the freeze. Public review copy SHA-256 74d28571: [REVIEW_PUBLIC.md](../research/candidates/v316-uniform-shadow-localization/review/REVIEW_PUBLIC.md).
- Proves, for real x>=256 and w in {2,4}:
  - |harmonicG q| <= (1−1/q)(kt(⌈x⌉)+kt(⌈wx⌉−1)+|kt(k)|) + 1_{q∈blk}|kt(q)| at any discrete minimizing node k;
  - the uniform bound |harmonicG| <= 4·M0/√x;
  - the exact split Dtilde = smallShadow + largeShadow by sender q, keeping every prime power, with |smallShadow| <= 4·M0·x^η·log(2x) at the clipped cutoff ⌊x^{1/2+η}⌋;
  - the exact equivalence of the literal V305 predicate with LargeSenderBound for the same fixed σ. Here η=min(ε/2,1/4), K_ε=4·M0·(log 2+1/(ε−η)), and the witness is C+|σ|K_ε with the same X0.
- It supplies no bound on largeShadow and does not prove the V305 signed bound. No RH node. Axioms exactly propext, Classical.choice, Quot.sound.

**V317 (2026-11-14): tie-defect transport on the original octavians, structural.**
- Sources: [V317Ring.lean](../research/candidates/v317-tie-defect-transport/V317Ring.lean), [V317Involution.lean](../research/candidates/v317-tie-defect-transport/V317Involution.lean), [V317Native.lean](../research/candidates/v317-tie-defect-transport/V317Native.lean) and [V317Audit.lean](../research/candidates/v317-tie-defect-transport/V317Audit.lean).
- Author: Claude formalizer. Independent review: PASS by a fresh Codex reviewer (source/statement review, then a fresh rebuild whose 17 objects and logs are byte-identical to the author's). Public review copy SHA-256 9f907cdc: [REVIEW_PUBLIC.md](../research/candidates/v317-tie-defect-transport/review/REVIEW_PUBLIC.md).
- Proves, over every CommRing, for DesertOctavian.star/normSq/octConj and the committed V231.assoc:
  - identity M, [x,y,y·z] = [x,y,z]·y;
  - the tie-defect law (q·v̄)(v·c) − N(v)·(q·c) = [v,q,c]·v;
  - the trace laws Re([v,q,c]·v) = 0 and Re((q·v̄)(v·c)) = N(v)·Re(q·c);
  - the involution first slot [v̄, q·v̄, v·c] = −[v,q,c]·v²;
  - flexibility on the second slot;
  - the record transport (q,c) ↦ (q·v̄, v·c) applied twice multiplies by N(v).
- Native corollaries on lattice coefficients through physical_latticeProduct: latticeN of the transported source is latticeN(v)²·latticeN(q·c), and the real coordinate scales by latticeN(v). Both are preserved for latticeN v = 1, and the native inverse transport holds for a unit.
- It supplies no weight coupling, history map, signed bound or V305 step. No RH node. Axioms exactly propext, Classical.choice, Quot.sound.

**V318 (2026-11-14): left-Moufang lattice identities on the original octavians, structural.**
- Sources: [V318Ring.lean](../research/candidates/v318-moufang-left-lattice/V318Ring.lean), [V318Native.lean](../research/candidates/v318-moufang-left-lattice/V318Native.lean) and [V318Audit.lean](../research/candidates/v318-moufang-left-lattice/V318Audit.lean).
- Author: Claude formalizer. Independent review: PASS by a fresh Codex reviewer (source/statement review, then a fresh rebuild whose 16 objects and logs are byte-identical to the author's). Public review copy SHA-256 b4119156: [REVIEW_PUBLIC.md](../research/candidates/v318-moufang-left-lattice/review/REVIEW_PUBLIC.md).
- Proves, over every CommRing, for DesertOctavian.star/normSq/octConj and the committed V231.assoc:
  - left Moufang, z(x(zy)) = ((zx)z)y;
  - the Λ-formula N(v)·v̄(qc) = ((v̄q)v̄)(vc);
  - the defect split v̄(qc) − (v̄q)c = [v,q,c];
  - the D-law in record form (((v̄q)v̄)v)c = N(v)·((v̄q)c).
- Native corollary for latticeN v = 1, through physical_latticeProduct, with explicit witnesses y = (vx)v and x = (v̄y)v̄: the native left multiples satisfy L_{vc} = v̄·L_c as sets.
- It supplies no canonical transport, history map, weight coupling, signed bound or V305 step. No RH node. Axioms exactly propext, Classical.choice, Quot.sound.

Complete original scope and dependency detail:
[historical RH map](../evidence/source/lattice-graph/research/rh-coordination/RH_PROOF_MAP.md),
[sign map](../evidence/source/lattice-graph/research/rh-coordination/SIGN_PROOF_MAP.md),
[ascent reconciliation](../evidence/source/lattice-graph/research/rh-coordination/ASCENT_RECONCILIATION.md)
and [145-claim inventory](../evidence/source/lattice-graph/research/rh-coordination/STATE.json).
Resolve their original paths through the publication manifests; historical
links and job rows describe the original workspace.
