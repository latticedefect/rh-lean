# B8_doors_misc triage: doors/, bridge ports and the rest

Batch B8 (33 files; plans_2026-10-30/window_doors/PhotonFree.lean, listed under B4, is triaged here too as asked: 34 files, 777 theorems). Rows: `dag/triage/B8_doors_misc.tsv`. Method: every compiled file audited with `#print axioms` (no code-level `axiom` anywhere; 10 code-level `sorry`), `dag/dupscan.tsv` matches confirmed by Lean defeq checks (`isDefEq` of the two statements, `work_scan/agent_B8/chk*.lean`), copies across Finite/Full and Door3/HZero compared by a closure hash of the statement and its local defs, `lean_run_code` for the special cases. Door3Gas.lean (not compiled by the scan) was compiled by me against `work_scan/agent_B7/build`.

## Summary

Verdicts over 777 theorems: NEW 505, IN_DAG 145, COPY 62, CANONICAL 50, SPECIAL_CASE_OF 12, IN_MATHLIB 3.

* **File whole (11):** connes_vansuijlekom/Full, bridge_port/Connect, GramPhotonSplit, HalfChain, doors/ghost/Ghost, flips/Flips, paths/FirstFailure, Shedding, WeightDynamic, span/Span, specz_examples/SpecGraphExamples.
* **File except the listed copies (13):** doubling, bet, bridge_port/KappaRH, VisibleZeros, collab/OriginalMellinRH, counting, doors/door1, door2, door3/Door3, door3/Door3Gas, doors/door4, paths/Casimir, riemannroch/RiemannRoch.
* **Skip (10):** connes_vansuijlekom/Finite (by Full), bridge_port/ArgumentPrinciple (sealed RH.ArgumentPrinciple), door3/B_scratch (Door3 and Vendor Polya), door3/Gas_scratch (Door3Gas), doors/hzero/HZero (Vendor.Nov01.Polya), paths/KreinGuptaBleuler, SpecZCohomology, WeilHodge (one-line Hub consequences), paths/WeilRiemannRoch (by RiemannRoch), window_doors/PhotonFree (old tree, subsumed).
* **Scratch vs final:** B_scratch (11 thms) is a subset of Door3 (31), whose analytic block HZero repeats verbatim; all of it, and the proof of H_zero in HZero, is already sealed in Vendor.Nov01.Polya. Gas_scratch (16) is defeq to a subset of Door3Gas (24). Finite (15) is hash-equal to a subset of Full (56). WeilRiemannRoch (4) is copied inside RiemannRoch (43). Door1 (14) shares 4 algebra lemmas with Ghost (26), which is the fuller file.
* **New routes (hypotheses in the section below):** the twisted-bound door (Seth Schultz), `rh_of_allLevels`, the Lee-Yang family door, the Hankel route, plus reformulations whose hypothesis is equivalent to RH (Casimir transfer, coupled primon limit, Riemann-Roch effectivity). None of them is in `dag/ROUTES.md`.
* **Open code sorries (10): 6 genuinely open, 2 already closed in the DAG, 2 converses.** Open: `Door1.noNegPlane_step`, `Door1.ghost_approx`, `Door2.photonFree_two_three` (all three are pieces of the live open `widen_core`), `Door3.realRooted_near_zero` (the hypothesis of the sealed Polya door), `Door3Gas.coupledPrimonLimit_core`, `Door4.rh_of_hankel_moment_posSemidef`. Closed in the DAG: `Door3.H_zero` (sealed, proof in HZero) and `Ghost.negExists_level` (sealed as RH.GhostDigamma). Converses only: `Door2.kreinRep_of_rh`, `Door4.mertensSqrt_of_rh`.
* **Surprises:** (1) dupscan flags sorry-dependent statements `RiemannHypothesis` as IN_DAG (3 theorems) and conflates Thesis-RH with Mathlib-RH by last component (3 false positives, plus `Door4.logDeriv_xi_one_sub` vs Shot); it also misses copies that mention local defs (`Doubling.E4_mul_E4`, `reflect_im/re/reflect`, `poleMoment_smul`: 5 corrected to IN_DAG). (2) `Door3.realRooted_near_zero` is exactly the hypothesis of a sealed door and is not stated as a theorem in the DAG: it is the open de Bruijn-Newman frontier. (3) Door3Gas "compile error" in the scan is only a missing Ruelle dependency; it compiles. (4) `FirstFailure.rh_of_allLevels` shows widen_core is exactly the integer induction step. (5) Three "paths" files (KreinGuptaBleuler, SpecZCohomology, WeilHodge) are one-line restatements of sealed Hub / HodgeRealisation theorems.

## Files

### `plans_2026-10-31/connes_vansuijlekom/Finite.lean`

* **Recommendation:** SKIP: superseded by plans_2026-10-31/connes_vansuijlekom/Full.lean
* **Counts (15 theorems):** COPY 15
* **Open sorries / notes:** all 15 theorems (21 with structure projections) are hash-equal to their Full.lean copies (closure hash of statement and local defs); Full.lean is the strict superset.
* **Routes served:** none (Connes-van Suijlekom program; no door consumes it)
* **New routes in this file:** none

### `plans_2026-10-31/connes_vansuijlekom/Full.lean`

* **Recommendation:** FILE whole
* **Counts (56 theorems):** CANONICAL 15, NEW 39, SPECIAL_CASE_OF 2
* **Open sorries / notes:** sorry-free, 1347 lines, compiles at the pin; imports the sealed Hurwitz theorems. The two half-plane Hurwitz lemmas are one-line applications of RH.Hurwitz.hurwitz_ne_zero (keep as local lemmas, not statements). Canonical for the 15 theorems Finite.lean also has.
* **Routes served:** none. Thematic neighbours only: limit_real_zeros / limit_critical_line have the shape of RH.Thesis.Polya.rh_of_realRooted_near_zero and RH.Hurwitz.riemannHypothesis_of_zeroFree_limit, but CvS Thm 6.1 concludes 'all zeros of the FT of the even ground state of q are real', not RH; it needs the Weil form instantiated (B4 connes_consani is the neighbour).
* **New routes in this file:** none

### `plans_2026-10-31/doubling/Doubling.lean`

* **Recommendation:** FILE except finrank_weight_eight, eq_of_finrank_one, E4_mul_E4
* **Counts (36 theorems):** IN_DAG 3, NEW 33
* **Open sorries / notes:** sorry-free, Mathlib only. The three named statements are already vendored in Vendor.Nov02.CascadeBridge (D16Rung; its E4_mul_E4 says 'copied from Doubling.E4_mul_E4'; defeq-checked). dupscan listed only 2 of the 3 (E4_mul_E4 was missed because the E8 constants differ).
* **Routes served:** none (E8 theta / level-one modular forms; nearest DAG material is RH.CascadeBridge.D16Rung and RH.E8Hodge, neither of which these statements are wired to beyond the 3 copies)
* **New routes in this file:** none

### `plans_2026-11-01/bet/Bet.lean`

* **Recommendation:** FILE except the Door-2 Fourier copies (D2.ft_conv, D2.autocorr_inv, D2.integrable_sq_cos, D2.primeComb_fourier, D2.weilForm_fourier, isWindow_mono: COPY of Door2.lean; D2.cosTransform_continuous_aux, D2.autocorr_fourier_proof, D2.autocorr_fourier: IN_DAG LevyEnergy)
* **Counts (86 theorems):** CANONICAL 1, COPY 6, IN_DAG 3, NEW 76
* **Open sorries / notes:** sorry-free. Canonical for integrableOn_sq_primeSym (Counting.lean has a copy). The negative results (bet_S2_fails, not_leakAt_of_window, energy_violation, no_uniform_leakage) are a verdict for LIVE_PROOF section 8 (check whether the 2026-11-01 Bet note is already there).
* **Routes served:** LIVE path: RH.Thesis.PhotonFree.photonFree_iff_rh / zeta_ne_zero_of_photonFree (photon-free positivity at level x), and through PFLevel the live open widen_core. Contents: frequency split W=IR_T+UV_T, explicit UV dominance threshold T(x), S3 <-> PFAt equivalence, S1+S2 => PFAt (conditional), and the refutation of S2.
* **New routes in this file:** none concluding RH. One equivalence with a sealed prop: Bet.photonFree_iff_S3 : PhotonFreePositivity <-> forall x>1, S3 x (Tcut x) (a restatement, not progress)

### `plans_2026-11-01/bridge_port/ArgumentPrinciple.lean`

* **Recommendation:** SKIP: superseded by the sealed RH.ArgumentPrinciple (18 of 33 statements are IN_DAG and defeq-checked, including the argument principle for entire functions rectIntegral_mul_logDeriv_entire and its normalised form; the other 15 are internal helper lemmas that nothing in KappaRH.lean or Connect.lean uses)
* **Counts (33 theorems):** IN_DAG 18, NEW 15
* **Open sorries / notes:** sorry-free. If KappaRH.lean is filed, re-point its `import bridge_port.ArgumentPrinciple` at the sealed Theorems.Thm_RH_ArgumentPrinciple_* (defeq-checked, so the statements carry over).
* **Routes served:** RH.Shot.zeta_ne_zero_of_weil_positivity (the door that uses RH.ArgumentPrinciple.rect/bdry)
* **New routes in this file:** none

### `plans_2026-11-01/bridge_port/Connect.lean`

* **Recommendation:** FILE whole
* **Counts (3 theorems):** NEW 3
* **Open sorries / notes:** 3 theorems, sorry-free. Imports bridge_port.VisibleZeros (NegPlaneG) and the sealed pfSpan_iff_index_le_one. Bridge kappa<=1 => real index<=1 => photon-free span positivity of the Weil Gram matrix.
* **Routes served:** RH.ConnectWeil.riemannHypothesis_of_matrices (PFMat via pfSpan) and the live open widen_core (pfSpan_iff_index_le_one); same inertia statement as Door1.NoNegPlane
* **New routes in this file:** none

### `plans_2026-11-01/bridge_port/GramPhotonSplit.lean`

* **Recommendation:** FILE whole
* **Counts (9 theorems):** NEW 9
* **Open sorries / notes:** 9 theorems, sorry-free, Mathlib only (exact photon/cusp split of a Gram form, Cauchy-Schwarz after the split, low-bound exponents in OpenAI's form).
* **Routes served:** none: no sealed door consumes it (supports the bridge's low-side estimates)
* **New routes in this file:** none

### `plans_2026-11-01/bridge_port/HalfChain.lean`

* **Recommendation:** FILE whole (low priority)
* **Counts (29 theorems):** NEW 29
* **Open sorries / notes:** 29 theorems, sorry-free, Mathlib only. OpenAI 7/8 chain: continuation-margin arithmetic and nonzero_of_common_signal(_half), a zero-free-region tool for Re s > beta - margin > 1/2.
* **Routes served:** none: it yields zero-freeness of a regularised L-function, not a door concluding RH or the leaf
* **New routes in this file:** none

### `plans_2026-11-01/bridge_port/KappaRH.lean`

* **Recommendation:** FILE except llc_re, llc_im, urc_re, urc_im (IN_DAG RH.CMStrip.StripLevel.*)
* **Counts (17 theorems):** IN_DAG 4, NEW 13
* **Open sorries / notes:** 17 theorems, sorry-free. Re-point the ArgumentPrinciple import to the sealed one. visible_on_line_of_kappa_f is the bare-level form of 'kappa<=1 => the level's visible zeros lie on the line', which is the per-level input of the open RH.SymmetricLevels door.
* **Routes served:** OPEN RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels (visible zeros on the line, per level); also RH.PhotonSector.riemannHypothesis_of_photonTower neighbours
* **New routes in this file:** none (the tower form KappaRH.riemannHypothesis_of_kappaOne was deliberately not ported: see bridge_port/NOTES.md)

### `plans_2026-11-01/bridge_port/VisibleZeros.lean`

* **Recommendation:** FILE except reflect_reflect (IN_DAG Zeta23.ZeroSide.reflect_reflect, defeq-checked; dupscan missed it)
* **Counts (13 theorems):** IN_DAG 1, NEW 12
* **Open sorries / notes:** 13 theorems, sorry-free, Mathlib only. offline_pair_negPlane / no_offline_of_noNegPlane / visible_on_line_of_noNegPlane: a level whose Hermitian form has no negative plane has no visible off-line zero.
* **Routes served:** OPEN RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels; the real-form analogue is Door1.NoNegPlane (index<=1) for the live widen_core
* **New routes in this file:** none

### `plans_2026-11-01/collab/OriginalMellinRH.lean`

* **Recommendation:** FILE except re_lt_one_of_zero (IN_MATHLIB, contrapositive of riemannZeta_ne_zero_of_one_le_re; checked)
* **Counts (30 theorems):** IN_MATHLIB 1, NEW 29
* **Open sorries / notes:** 30 theorems, sorry-free, Mathlib only (Seth Schultz, ported). NEW DOOR: riemannHypothesis_of_twisted_bound. Also the no-go false_of_twisted_bound_vonMangoldt (the uncompensated twisted bound is false), which belongs in LIVE_PROOF section 8.
* **Routes served:** none yet: it is a new door (hypothesis below), not in dag/ROUTES.md
* **New routes in this file:** riemannHypothesis_of_twisted_bound (t : R) (h : forall eps > 0, psum (symTwist (vonM - 1) t) =O[atTop] fun x => x ^ eps) : RiemannHypothesis  [sum_{n<=x} (Lambda(n)-1)(n^{-s0}+n^{-conj s0}) with s0=1/2+it]

### `plans_2026-11-01/counting/Counting.lean`

* **Recommendation:** FILE except the Door-2 Fourier copies (Door2Verbatim.*: COPY of Door2.lean / Bet.lean; cosTransform_continuous_aux, autocorr_fourier_proof, autocorr_fourier: IN_DAG LevyEnergy), rh_iff_strip (SPECIAL_CASE_OF Hub), reflect_im, reflect_re (IN_DAG Zeta23.ZeroSide), cosh_add_pi_I, sinh_add_pi_I (IN_MATHLIB), continuousOn_digamma_re_pos, continuous_digamma_line, continuous_archKernel, digamma_conj (IN_DAG)
* **Counts (66 theorems):** COPY 6, IN_DAG 9, IN_MATHLIB 2, NEW 48, SPECIAL_CASE_OF 1
* **Open sorries / notes:** sorry-free. File says its section D is 'a true restatement of RH, not progress'. N₀_le_N is NOT a copy of LineCount.N₀_le_N (defeq NO: different N0).
* **Routes served:** PhotonFree live path (archKernel = 2 theta', Weil form = thermal floor - prime half-flips); otherwise interpretation (throat correlator, Hardy Z, zero counting)
* **New routes in this file:** no door. Equivalences with RH: rh_iff_strip (special case of the Hub), rh_iff_count (RH <-> forall T>0, N0 T = N T), rh_iff_floor_ge_flips (RH <-> forall x>1, forall pole-free window g of level x, flipTerm x g <= floorTerm g)

### `plans_2026-11-01/doors/door1/Door1.lean`

* **Recommendation:** FILE except weilForm_eq_Aq_add, isWindow_lin2, Aq_lin2, noNegPlane_of_pf (COPY: canonical in doors/ghost/Ghost.lean) and riemannHypothesis_door1 (statement = sealed root, proof rests on sorry: keep as a route note, not a Thm stub)
* **Counts (14 theorems):** COPY 4, IN_DAG 1, NEW 9
* **Open sorries / notes:** 2 code sorries. The substantive content is widenCore_of_noNegPlane_ghost / noNegPlane_of_widenCore (WidenCore n = index<=1 + weak ghost) and the two open halves.
* **Routes served:** LIVE open RH.Stitch.TransferStep.widen_core: WidenCore n is split into S1 noNegPlane_step and S2 ghost_approx (Ghost.lean shows S2 is circular with WidenCore: ghost_imp_widenCore_or_index)
* **New routes in this file:** riemannHypothesis_door1 : RiemannHypothesis (no hypotheses; rests on sorry noNegPlane_step and ghost_approx) - the root statement again, via a different split of widen_core

### `plans_2026-11-01/doors/door2/Door2.lean`

* **Recommendation:** FILE except cosTransform_continuous_aux, autocorr_fourier_proof, autocorr_fourier (IN_DAG LevyEnergy)
* **Counts (22 theorems):** CANONICAL 6, IN_DAG 3, NEW 13
* **Open sorries / notes:** 2 code sorries. Canonical for the Fourier copies (ft_conv, autocorr_inv, integrable_sq_cos, primeComb_fourier, weilForm_fourier, isWindow_mono) that Bet.lean and Counting.lean repeat.
* **Routes served:** RH.ConnectLeeYang.riemannHypothesis_of_evenSector' (this file gives the converse RH => even sector and sufficient conditions) and the live open widen_core (photonFree_two_three is widen_core at n=2)
* **New routes in this file:** evenSectorPositive_iff_rh : EvenSectorPositive <-> RiemannHypothesis (reverse direction NEW); evenSector_iff_photonFree : EvenSectorPositive <-> PhotonFreePositivity. No new door (the forward direction is the sealed sector door).

### `plans_2026-11-01/doors/door3/B_scratch.lean`

* **Recommendation:** SKIP: superseded by Door3.lean, itself superseded by the sealed Vendor.Nov01.Polya
* **Counts (11 theorems):** IN_DAG 11
* **Open sorries / notes:** all 11 theorems are IN_DAG (RH.Thesis.Polya.*, defeq-checked) and copies of the Door3.lean block.
* **Routes served:** RH.Thesis.Polya.rh_of_realRooted_near_zero (analytic input B1/B2)
* **New routes in this file:** none

### `plans_2026-11-01/doors/door3/Door3.lean`

* **Recommendation:** FILE except the 25 IN_DAG theorems (xi/toT lemmas, the analytic block, H_differentiable, H_jointContinuous, H_zero, tendstoLocallyUniformly_H, rh_of_realRooted_approximants(_smul), rh_of_realRooted_times) and the 3 COPY of connect_leeyang/RealZeroDoor.lean; door3_deBruijnNewman is a statement-only IN_DAG match; what is left to file is realRooted_near_zero (the open statement) and rh_of_leeYangFamilyConverges, with rh_of_gram_banach_approx recorded as a note (one-line special case of the Banach door)
* **Counts (31 theorems):** COPY 3, IN_DAG 25, NEW 2, SPECIAL_CASE_OF 1
* **Open sorries / notes:** 2 code sorries: H_zero (closed: proved in HZero.lean and sealed as RH.Thesis.Polya.H_zero) and realRooted_near_zero. door3_deBruijnNewman is the root statement; it adds nothing to RH.Thesis.Polya.rh_of_realRooted_near_zero applied to realRooted_near_zero (checked).
* **Routes served:** RH.Thesis.Polya.rh_of_realRooted_near_zero; also RH.Hurwitz.riemannHypothesis_of_zeroFree_limit (Lee-Yang family) and RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx
* **New routes in this file:** rh_of_leeYangFamilyConverges (h : LeeYangFamilyConverges) : RiemannHypothesis, where LeeYangFamilyConverges := exists P : N -> C -> C, c : N -> C, sigma : N -> R, (forall k, Differentiable (P k)) and (forall k, 0 < sigma k) and (forall k, c k != 0) and (forall k z, ||z||<1 -> P k z != 0) and (forall k z, z != 0 -> P k z = 0 -> P k (conj z)^-1 = 0) and TendstoLocallyUniformly (fun k t => c k * P k (exp (I*sigma k*t))) xiLine atTop. The file's own comment: 'strictly stronger than RH'. rh_of_gram_banach_approx is a special case of the sealed Banach door (checked).

### `plans_2026-11-01/doors/door3/Door3Gas.lean`

* **Recommendation:** FILE except zeta_nat_real, gammaR_nat, xi_even_ge, factorial_div_pow_tendsto (IN_DAG Vendor.Nov01.NoGoXi) and door3_leeYang_spine (root statement, rests on the core sorry)
* **Counts (24 theorems):** CANONICAL 16, IN_DAG 5, NEW 3
* **Open sorries / notes:** dupscan reports 'compile error' only because work_scan/build lacks Plans.Nov01.Ruelle.PrimonStages; compiled here (7 s) against work_scan/agent_B7/build, one code sorry: coupledPrimonLimit_core. Needs the Ruelle intake files (batch B7: PrimonStages, NSpinFull, PrimonFerromagnet, ...) filed first. Canonical for the 16 theorems Gas_scratch.lean duplicates.
* **Routes served:** RH.Hurwitz.riemannHypothesis_of_zeroFree_limit (ruelle_core per finite volume makes each c*Z_k zero-free on the strip; the sealed Hurwitz door carries the limit)
* **New routes in this file:** rh_of_coupledPrimonLimit (h : CoupledPrimonLimit) : RiemannHypothesis, CoupledPrimonLimit := exists c : C -> C, n, J, beta, q, IsGauge c and (forall k, 0 < beta k) and J >= 0, symmetric and (forall k i, (q k i).Prime) and injective and TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (beta k) (q k) s) xi atTop Strip. rh_iff_coupledPrimonLimit : RiemannHypothesis <-> CoupledPrimonLimit (so the core sorry is RH-strength and cannot be proved independently). door3_leeYang_spine : RiemannHypothesis rests on that sorry.

### `plans_2026-11-01/doors/door3/Gas_scratch.lean`

* **Recommendation:** SKIP: superseded by Door3Gas.lean
* **Counts (16 theorems):** COPY 16
* **Open sorries / notes:** all 16 theorems are defeq to the Door3Gas theorems of the same name (checked); Gas_scratch keeps a local copy of isingZ.
* **Routes served:** none
* **New routes in this file:** none

### `plans_2026-11-01/doors/door4/Door4.lean`

* **Recommendation:** FILE except casimir_re, casimir_floor_iff, re_half_of_normSq (COPY: canonical in scattering/Scattering.lean), casimir_im, normSq_of_ihara_quadratic (IN_DAG), rh_of_thesisRH, rh_of_mertensSqrt_mathlib (SPECIAL_CASE_OF Hub / MoebiusDoor)
* **Counts (35 theorems):** CANONICAL 4, COPY 3, IN_DAG 2, NEW 24, SPECIAL_CASE_OF 2
* **Open sorries / notes:** 2 code sorries: rh_of_hankel_moment_posSemidef (the Hankel converse) and mertensSqrt_of_rh (classical converse of the sealed Moebius door; needs Perron). Four more theorems depend on the first. logDeriv_xi_one_sub is NOT the sealed Shot one (dupscan false positive: Shot has its own xi).
* **Routes served:** RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter (Casimir transfer); RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh (Hankel route, sealed half = RH => det in cone); RH.Thesis.MoebiusDoor.rh_of_mertensSqrt
* **New routes in this file:** rh_of_casimirTransfer (h : CasimirTransfer) : Thesis.RiemannHypothesis and _mathlib form (CasimirTransfer := forall s, IsNontrivialZero s -> exists t : N -> C, (forall k, (casimir (t k)).im = 0 and 1/4 <= (casimir (t k)).re) and Tendsto (casimir (t k)) (casimir s)); casimirTransfer_iff_rh (so it IS RH). rh_of_hankel_moment_posSemidef (C0 < 0) (hpsd : forall h, (hankel (moment C0) h).PosSemidef) : Thesis.RiemannHypothesis [sorry]; rh_of_hankelLimit (hC : C0 < 0) (hL : HankelLimit C0), rh_of_brandtZeroTrace (hC : C0 < 0) (h : BrandtZeroTrace C0) [both rest on that sorry]; hankel_psd_iff_rh [sorry].

### `plans_2026-11-01/doors/ghost/Ghost.lean`

* **Recommendation:** FILE whole (replace the one sorry by the sealed lemma)
* **Counts (26 theorems):** CANONICAL 4, IN_DAG 1, NEW 21
* **Open sorries / notes:** 1 code sorry: negExists_level, which is ALREADY SEALED as RH.GhostDigamma.negExists_level (Solutions.S_RH_GhostDigamma_negExists_level, defeq-checked); using it makes ghost_approx_of_widenCore sorry-free. Canonical for the Door1 algebra (4 COPY).
* **Routes served:** LIVE open widen_core: GhostApprox iff index>=2 or (negative vector and PFq); widenCore_iff_noNegPlane_ghost; circularity ghost_imp_widenCore_or_index
* **New routes in this file:** none

### `plans_2026-11-01/doors/hzero/HZero.lean`

* **Recommendation:** SKIP: superseded by the sealed Vendor.Nov01.Polya
* **Counts (55 theorems):** IN_DAG 55
* **Open sorries / notes:** sorry-free (1290 lines, the proof of Polya's H 0 = Xi/4). All 36 public statements are IN_DAG (defeq-checked); H_zero is sealed as RH.Thesis.Polya.H_zero, the private helpers are inside the vendored RH.Thesis.Polya.HZero.
* **Routes served:** RH.Thesis.Polya.rh_of_realRooted_near_zero (B3)
* **New routes in this file:** none

### `plans_2026-11-01/flips/Flips.lean`

* **Recommendation:** FILE whole
* **Counts (43 theorems):** NEW 43
* **Open sorries / notes:** 43 theorems, sorry-free. Conditional reduction of the live open statement: widenCore_of_dilation_galerkin (WidenCore n from nondegeneracy along the dilation path of a Galerkin sequence), pfMat_of_nondeg_dilation, pfSpan_of_dilation; abstract part is Mathlib-only matrix lemmas (exists_threshold, pdOn_of_path).
* **Routes served:** LIVE open RH.Stitch.TransferStep.widen_core (the hypotheses DilationContinuous and NondegAlong are what remains); realRooted_of_no_collision is a degree-2 shadow of the Polya door
* **New routes in this file:** none (conclusions are WidenCore / PFMat / PFSpan, not RH)

### `plans_2026-11-01/paths/Casimir.lean`

* **Recommendation:** FILE except casimir_re, casimir_floor_iff, re_half_of_normSq, casimir_floor_167 (COPY: canonical in scattering/Scattering.lean), casimir_im (IN_DAG GraphCasimir.casimir_im_eq), rh_of_casimirTransfer (COPY-variant of Door4; same idea over the Mathlib zero set, not defeq)
* **Counts (8 theorems):** COPY 5, IN_DAG 1, NEW 2
* **Open sorries / notes:** sorry-free. What is left to file: rh_iff_casimir_floor (Mathlib-zero-set sibling of the sealed rh_iff_casimir_ge_quarter) and casimir_floor_41.
* **Routes served:** RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter
* **New routes in this file:** rh_of_casimirTransfer (h : Paths.Casimir.CasimirTransfer) : RiemannHypothesis (equivalent to RH; Door4 has the better-formulated version); rh_iff_casimir_floor : RiemannHypothesis <-> forall s, zeta s = 0 -> (not exists n, s = -2(n+1)) -> s != 1 -> (casimir s).im = 0 and 1/4 <= (casimir s).re

### `plans_2026-11-01/paths/FirstFailure.lean`

* **Recommendation:** FILE whole
* **Counts (2 theorems):** NEW 2
* **Open sorries / notes:** 2 theorems, sorry-free (imports Vendor.Nov01.WidenCore).
* **Routes served:** LIVE open widen_core: rh_of_allLevels says PFLevel n for every integer n>=2 already gives RH (sealed widen_core door plus weilForm_succ_eq), so widen_core is an induction step n -> n+1; first_failure is the minimal-counterexample form
* **New routes in this file:** rh_of_allLevels (h : forall n : N, 2 <= n -> RH.Thesis.Transfer.PFLevel n) : RiemannHypothesis - a small NEW door, not in ROUTES (sealed Transfer door needs the base and a real-variable step instead)

### `plans_2026-11-01/paths/KreinGuptaBleuler.lean`

* **Recommendation:** SKIP: nothing new (physical_span_iff_index_one is IN_DAG pfSpan_iff_index_le_one; rh_iff_physical_positive is a one-line consequence of the Hub)
* **Counts (2 theorems):** IN_DAG 1, SPECIAL_CASE_OF 1
* **Open sorries / notes:** sorry-free.
* **Routes served:** PhotonFree live path / RH.Hub.leaf_iff_photonFree
* **New routes in this file:** none new (rh_iff_physical_positive : RiemannHypothesis <-> forall x>1, PhysicalPositive x is the Hub equivalence, PhysicalPositive being PhotonFreePositivity unfolded)

### `plans_2026-11-01/paths/Shedding.lean`

* **Recommendation:** FILE whole
* **Counts (4 theorems):** NEW 4
* **Open sorries / notes:** 4 theorems, sorry-free: casimir_mul_completed, xi_eq_neg_half_casimir, zeta_eq_zero_iff_shed, leaf_iff_shed.
* **Routes served:** none (algebraic reformulation of the completed zeta); leaf_iff_shed restates the leaf as C(s) Lambda0(s) != 1 on Re s>1/2
* **New routes in this file:** leaf_iff_shed : (forall s, 1/2<re s -> s != 1 -> zeta s != 0) <-> (forall s, 1/2<re s -> s != 1 -> casimir s * completedRiemannZeta0 s != 1) - an equivalence of the leaf, not a door

### `plans_2026-11-01/paths/SpecZCohomology.lean`

* **Recommendation:** SKIP: nothing new (rh_of_specZCohomology is a special case of the sealed rh_of_hodgeRealisation through hodgeRealisation_of_specZCohomology; Vendor.Nov02.HodgeRealisation already holds a verbatim copy of the structure)
* **Counts (1 theorems):** SPECIAL_CASE_OF 1
* **Open sorries / notes:** sorry-free.
* **Routes served:** RH.HodgeRealisation.rh_of_hodgeRealisation
* **New routes in this file:** none new

### `plans_2026-11-01/paths/WeightDynamic.lean`

* **Recommendation:** FILE whole
* **Counts (5 theorems):** NEW 5
* **Open sorries / notes:** 5 theorems, sorry-free: L(n^j,s)=zeta(s-j), L(sigma_j,s)=zeta(s)zeta(s-j) (no Mathlib statement found), two copies of every zero offset by j/2.
* **Routes served:** none
* **New routes in this file:** none

### `plans_2026-11-01/paths/WeilHodge.lean`

* **Recommendation:** SKIP: nothing new (WeilHodgeIndex is PhotonFreePositivity negated; both theorems are one-line Hub consequences, checked in Lean)
* **Counts (2 theorems):** SPECIAL_CASE_OF 2
* **Open sorries / notes:** sorry-free.
* **Routes served:** PhotonFree live path / RH.Hub.leaf_iff_photonFree
* **New routes in this file:** none new (rh_iff_weilHodgeIndex : RiemannHypothesis <-> WeilHodgeIndex)

### `plans_2026-11-01/paths/WeilRiemannRoch.lean`

* **Recommendation:** SKIP: superseded by riemannroch/RiemannRoch.lean (all 4 theorems are COPY; RiemannRoch.lean has the repaired WeilRRQ)
* **Counts (4 theorems):** COPY 4
* **Open sorries / notes:** sorry-free.
* **Routes served:** PhotonFree live path (degenerate target)
* **New routes in this file:** rh_of_weilRR (R : forall x>1, WeilRR x) : RiemannHypothesis - equivalent to RH for any Eff (RiemannRoch.lean proves it), degenerate

### `plans_2026-11-01/riemannroch/RiemannRoch.lean`

* **Recommendation:** FILE except weilForm_nonneg_of_rh (SPECIAL_CASE_OF RH.Window.windowPositivity_of_rh) and poleMoment_smul (IN_DAG RH.HodgeRealisation.poleMoment_smul)
* **Counts (43 theorems):** CANONICAL 4, IN_DAG 1, NEW 37, SPECIAL_CASE_OF 1
* **Open sorries / notes:** sorry-free, 526 lines. Canonical for the WeilRR family (isWindow_neg, poleMoment_neg, physical_of_weilRR, rh_of_weilRR). Result: the original WeilRR target is degenerate (equivalent to RH whatever Eff is), the repaired WeilRRQ at x is exactly photon-free positivity at x, h1 >= 0 is exactly RH, natural Eff classes fail rr.
* **Routes served:** PhotonFree live path (nonempty_weilRRQ_iff_pfAt; Euler-characteristic dictionary); the arakelov_rr / theta part is unconditional curve-level material
* **New routes in this file:** rh_of_weilRR (R : forall x>1, WeilRR x), rh_of_weilRRQ (R : forall x>1, WeilRRQ x) : RiemannHypothesis; iffs: exists_weilRR_iff_rh, weilRRQ_iff_rh, h1_nonneg_iff_rh, rr_any_eff_iff_rh (E with eff_pole). All are RH restated (the hypotheses are equivalent to RH).

### `plans_2026-11-01/span/Span.lean`

* **Recommendation:** FILE whole
* **Counts (11 theorems):** NEW 11
* **Open sorries / notes:** 11 theorems, sorry-free. scaffold_Tm167 is a former thesis axiom, here proved. free_representation_iff shows the 'isometry minus contraction' hypothesis of the Window doors is just W >= 0.
* **Routes served:** RH.Window.zeta_ne_zero_of_krein_double / golden_fold (their hypothesis hW carries no content beyond W>=0); BrandtTower at 167
* **New routes in this file:** none

### `plans_2026-11-01/specz_examples/SpecGraphExamples.lean`

* **Recommendation:** FILE whole (low priority: sanity examples)
* **Counts (21 theorems):** NEW 21
* **Open sorries / notes:** 21 theorems, sorry-free. Ramanujan 167 passes, two copies of K4 and a bound-1 variant fail, one K4 passes; specGraph_iff : SpecGraph <-> photon-free positivity of a finite form.
* **Routes served:** RH.HodgeRealisation.rh_of_hodgeRealisation (SpecZCohomology specification examples)
* **New routes in this file:** none

### `plans_2026-10-30/window_doors/PhotonFree.lean`

* **Recommendation:** SKIP: superseded by the sealed PhotonFree / Hub doors (imports the old RiemannHypothesis.* tree, which is not built; triaged by reading)
* **Counts (4 theorems):** IN_DAG 1, NEW 2, SPECIAL_CASE_OF 1
* **Open sorries / notes:** leaf_of_thesisRH = sealed RH.Window.leaf_of_thesisRH. stability_of_photonFree_and_payment and zeta_ne_zero_of_photonFree_and_payment take hfree (= PhotonFreePositivity unfolded) plus a Cauchy-Schwarz payment and a pole-normalised window family; the payment hypotheses are unused (checked in the repo vocabulary: hfree alone gives StabilityHypothesis and the leaf through the sealed Hub / zeta_ne_zero_of_photonFree). quad_nonneg_of_cs is an elementary quadratic lemma not in Mathlib (exact? fails).
* **Routes served:** PhotonFree live path
* **New routes in this file:** zeta_ne_zero_of_photonFree_and_payment (e, he, he1, hfree, hpay, hepos) : forall s, 1/2<re s -> zeta s != 0 - strictly weaker than the sealed zeta_ne_zero_of_photonFree (h : PhotonFreePositivity)

## Open code-level `sorry` (no `axiom` anywhere in the batch)

| file | theorem | states | route it blocks |
|---|---|---|---|
| `doors/door1/Door1.lean` | `noNegPlane_step` | forall n>=2, NoNegPlane n n -> NoNegPlane n (n+1): no new negative plane when the support widens from level n to n+1 with the prime cut at n (S1; RH-strength given ghost_approx) | live open widen_core (index half of WidenCore n); also blocks noNegPlane_all and riemannHypothesis_door1 |
| `doors/door1/Door1.lean` | `ghost_approx` | forall n>=2, GhostApprox n (n+1): a uniformly negative vector whose pairing with every pole-free window is arbitrarily small (S2). Ghost.lean shows it is circular with WidenCore (ghost_imp_widenCore_or_index) | live open widen_core (ghost half); blocks riemannHypothesis_door1 |
| `doors/door2/Door2.lean` | `kreinRep_of_rh` | RiemannHypothesis -> forall x>1, KreinRep x (positive Krein representation of the Weil form; needs the explicit formula) | no route to RH (it is the converse); blocks only evenSector-from-RH style statements |
| `doors/door2/Door2.lean` | `photonFree_two_three` | forall x in (2,3], forall pole-free window g of level x, 0 <= weilForm x g, i.e. widen_core at n=2; the file reports it TRUE numerically (receipt 2026-11-01_widen_budget) | live open widen_core (instance n=2) |
| `doors/door3/Door3.lean` | `H_zero` | forall z, H 0 z = (1/4) xiLine z (Polya 1926). CLOSED: proved in HZero.lean, sealed as RH.Thesis.Polya.H_zero | nothing in the DAG (already sealed); blocks Door3.rh_of_realRooted_times only in the intake file |
| `doors/door3/Door3.lean` | `realRooted_near_zero` | forall eps>0, exists t, 0<=t<eps and RealRooted t (de Bruijn-Newman Lambda<=0, RH-strength); literally the hypothesis of the sealed RH.Thesis.Polya.rh_of_realRooted_near_zero | RH.Thesis.Polya.rh_of_realRooted_near_zero (blocks door3_deBruijnNewman) |
| `doors/door3/Door3Gas.lean` | `coupledPrimonLimit_core` | CoupledPrimonLimit (coupled primon-gas partition functions times a gauge converge to xi on the strip); RH-strength: rh_iff_coupledPrimonLimit | RH.Hurwitz.riemannHypothesis_of_zeroFree_limit via rh_of_coupledPrimonLimit (blocks door3_leeYang_spine) |
| `doors/door4/Door4.lean` | `rh_of_hankel_moment_posSemidef` | forall C0<0, (forall h, (hankel (moment C0) h).PosSemidef) -> Thesis.RiemannHypothesis (the Hankel converse; RH-strength) | Hankel route (new door): blocks rh_of_hankelLimit(_mathlib), rh_of_brandtZeroTrace, hankel_psd_iff_rh |
| `doors/door4/Door4.lean` | `mertensSqrt_of_rh` | Thesis.RiemannHypothesis -> MertensSqrt (Littlewood 1912; needs Perron) | none (converse of the sealed MoebiusDoor.rh_of_mertensSqrt) |
| `doors/ghost/Ghost.lean` | `negExists_level` | forall n>=2, NegExists n (n+1) (a negative vector at every Door-1 level). CLOSED in the DAG: sealed as RH.GhostDigamma.negExists_level (defeq-checked) | nothing (already sealed); blocks ghost_approx_of_widenCore only in the intake file |

## Theorems concluding RH / the leaf / zeta s != 0 that are not (or not exactly) in the DAG: exact hypotheses

Genuinely new doors or reformulations:

| theorem | hypotheses | conclusion | note |
|---|---|---|---|
| `OriginalMellinRH.riemannHypothesis_of_twisted_bound` | (t : R) (h : forall eps>0, psum (symTwist (vonM - 1) t) =O[atTop] fun x => x^eps) | RiemannHypothesis | NEW door; hypothesis is a one-height twisted compensated prime-sum bound (RH-strength, not claimed true or false here) |
| `FirstFailure.rh_of_allLevels` | (h : forall n : N, 2 <= n -> RH.Thesis.Transfer.PFLevel n) | RiemannHypothesis | NEW small door; proof = sealed riemannHypothesis_of_widen_core + weilForm_succ_eq; shows widen_core is exactly the induction step on integers |
| `Door3.rh_of_leeYangFamilyConverges` | (h : LeeYangFamilyConverges) [Lee-Yang family P_k converging locally uniformly to xiLine] | RiemannHypothesis | NEW door (file: strictly stronger than RH); built on the RealZeroDoor real-zero door |
| `Door3Gas.rh_of_coupledPrimonLimit` | (h : CoupledPrimonLimit) | RiemannHypothesis | NEW door via sealed Hurwitz; hypothesis EQUIVALENT to RH (rh_iff_coupledPrimonLimit), so it is a reformulation |
| `Door4.rh_of_casimirTransfer / rh_of_casimirTransfer_mathlib (and Casimir.rh_of_casimirTransfer)` | (h : CasimirTransfer) | Thesis.RiemannHypothesis / RiemannHypothesis | NEW doors, hypothesis EQUIVALENT to RH (casimirTransfer_iff_rh); only the closedness of the Casimir floor is proved |
| `Door4.rh_of_hankel_moment_posSemidef, rh_of_hankelLimit(_mathlib), rh_of_brandtZeroTrace` | (C0<0) (hpsd : forall h, PosSemidef (hankel (moment C0) h)) | (hL : HankelLimit C0) | (h : BrandtZeroTrace C0) | Thesis.RiemannHypothesis / RiemannHypothesis | NEW Hankel route; the first is the OPEN sorry (RH-strength), the others rest on it |
| `RiemannRoch.rh_of_weilRR, rh_of_weilRRQ (and WeilRiemannRoch.rh_of_weilRR)` | (R : forall x>1, WeilRR x) | (R : forall x>1, WeilRRQ x) | RiemannHypothesis | NEW doors but degenerate: exists_weilRR_iff_rh / weilRRQ_iff_rh show the hypothesis is equivalent to RH |
| `Door1.riemannHypothesis_door1, Door3.door3_deBruijnNewman, Door3Gas.door3_leeYang_spine` | (no hypotheses) | RiemannHypothesis | statement = the root; each rests on sorry (named above): alternative routes, not proofs; the first two reduce to sealed doors (widen_core / Polya) plus the open statements |

Doors that are already special cases of sealed doors (checked in Lean, nothing to file):

* Door4.rh_of_thesisRH (h : Thesis.RiemannHypothesis) : RiemannHypothesis = Hub.leaf_iff_thesisRH + leaf_iff_mathlibRH
* Door4.rh_of_mertensSqrt_mathlib (h : MertensSqrt) = sealed MoebiusDoor.rh_of_mertensSqrt + Hub
* Door3.rh_of_gram_banach_approx (L, hbanach) = sealed BanachWiden.riemannHypothesis_of_banach_approx with Q = sum of squares
* SpecZCohomology.rh_of_specZCohomology (C) = sealed rh_of_hodgeRealisation through hodgeRealisation_of_specZCohomology
* PhotonFree.zeta_ne_zero_of_photonFree_and_payment = sealed zeta_ne_zero_of_photonFree (payment hypotheses unused)

Equivalences with RH (or with PhotonFreePositivity) stated in this batch:

| theorem | statement | status |
|---|---|---|
| `Door2.evenSectorPositive_iff_rh` | EvenSectorPositive <-> RiemannHypothesis | forward = sealed ConnectLeeYang.riemannHypothesis_of_evenSector'; reverse (evenSectorPositive_of_rh) NEW |
| `Door2.evenSector_iff_photonFree` | EvenSectorPositive <-> PhotonFreePositivity | forward = sealed photonFreePositivity_of_evenSector; reverse NEW |
| `Counting.D.rh_iff_strip` | RiemannHypothesis <-> forall rho, IsNontrivialZero rho -> rho.re = 1/2 | SPECIAL_CASE_OF Hub (checked) |
| `Counting.D.rh_iff_count` | RiemannHypothesis <-> forall T>0, N0 T = N T | NEW (Counting.D.N, N0) |
| `Counting.B.rh_iff_floor_ge_flips` | RiemannHypothesis <-> forall x>1, forall g window x with poleMoment g = 0, flipTerm x g <= floorTerm g | NEW |
| `Casimir.rh_iff_casimir_floor` | RiemannHypothesis <-> forall s, zeta s = 0 -> not trivial -> s != 1 -> casimir s real and >= 1/4 | NEW (Mathlib-zero-set sibling of sealed rh_iff_casimir_ge_quarter) |
| `Door4.casimirTransfer_iff_rh` | CasimirTransfer <-> Thesis.RiemannHypothesis | NEW |
| `Door4.hankel_psd_iff_rh` | (C0<0) (forall h, PSD hankel) <-> Thesis.RiemannHypothesis | NEW, rests on sorry |
| `Door3Gas.rh_iff_coupledPrimonLimit` | RiemannHypothesis <-> CoupledPrimonLimit | NEW |
| `Krein.rh_iff_physical_positive` | RiemannHypothesis <-> forall x>1, PhysicalPositive x | SPECIAL_CASE_OF Hub (checked) |
| `WeilHodge.rh_iff_weilHodgeIndex / weilHodgeIndex_iff_photonFree` | RiemannHypothesis <-> WeilHodgeIndex; WeilHodgeIndex <-> PhotonFreePositivity | SPECIAL_CASE_OF Hub (checked) |
| `RiemannRoch.weilRRQ_iff_rh, exists_weilRR_iff_rh, h1_nonneg_iff_rh, rr_any_eff_iff_rh` | (forall x>1, Nonempty (WeilRRQ x)) <-> RH; (forall x>1, Nonempty (WeilRR x)) <-> RH; (forall x>1, forall window g, 0 <= h1W x g) <-> RH; (rr for any eff_pole-satisfying E) <-> RH | NEW |
| `Bet.photonFree_iff_S3` | PhotonFreePositivity <-> forall x>1, S3 x (Tcut x) | NEW (PhotonFreePositivity <-> RH is sealed photonFree_iff_rh) |

No theorem in the batch concludes `RH.Hub.Leaf` or `zeta s != 0` on Re s > 1/2 except PhotonFree.lean (`leaf_of_thesisRH`, `zeta_ne_zero_of_photonFree_and_payment`), both subsumed by sealed doors.

## Filing order hint

Door3Gas needs the B7 Ruelle files first. KappaRH and Connect need VisibleZeros first (and should import the sealed RH.ArgumentPrinciple instead of the port). Ghost before Door1 (Door1 keeps only the sorries and the WidenCore decomposition). Door2 before Bet and Counting are filed (their Fourier sections point at it).
