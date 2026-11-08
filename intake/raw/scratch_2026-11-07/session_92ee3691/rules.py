# per-file route/role rules.  first matching regex (on full name) wins; (regex, route, role)
NONE='none'
W='LIVE open RH.Stitch.TransferStep.widen_core'
PF='LIVE RH.Thesis.PhotonFree.photonFree_iff_rh / zeta_ne_zero_of_photonFree'
EV="RH.ConnectLeeYang.riemannHypothesis_of_evenSector'"
MAT='RH.ConnectWeil.riemannHypothesis_of_matrices'
POLYA='RH.Thesis.Polya.rh_of_realRooted_near_zero'
HURW='RH.Hurwitz.riemannHypothesis_of_zeroFree_limit'
MERT='RH.Thesis.MoebiusDoor.rh_of_mertensSqrt'
CAS='RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter'
WEILPOS='RH.Shot.zeta_ne_zero_of_weil_positivity'
SYM='OPEN RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels'
BANACH='RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx'
WIN='RH.Window.zeta_ne_zero_of_krein_double / golden_fold'
HODGE='RH.HodgeRealisation.rh_of_hodgeRealisation'
RULES={
'Finite.lean':[
 (r'.', 'none (Connes-van Suijlekom program; no door consumes it)', 'finite-dimensional core of CvS Thm 5.6 (special-form matrices, real roots of the kernel vector polynomial); subset of Full.lean')],
'Full.lean':[
 (r'upper_halfplane_zeroFree_limit|lower_halfplane_zeroFree_limit', HURW+' (pattern)', 'Hurwitz on a half-plane; one-line application of RH.Hurwitz.hurwitz_ne_zero'),
 (r'limit_real_zeros|limit_critical_line', 'none (shape of '+POLYA+' / '+HURW+': real zeros survive locally uniform limits)', 'step (iii) of CvS Thm 6.1: zeros of the limit of real-rooted FTs are real'),
 (r'theorem_6_1|approx_step|ground_state_step|theorem_6_1_of_approx', 'none (CvS Thm 6.1 is about the ground state of q, not yet instantiated with the Weil form; neighbour: B4 connes_consani)', 'CvS Thm 6.1 assembly: min-max approximation of the even ground state by trig polynomials, hence real zeros of its FT'),
 (r'rayleigh_ritz|spec_coords|dot_expand|coord_Av|quad_expand|psd_sub_of_lower|mulVec_comp_involutive|sum_comp_invol|even_of_simple', 'none (CvS program)', 'finite-dimensional linear algebra for the min-max step (Rayleigh-Ritz, spectral coordinates, parity)'),
 (r'hk|ftl2|summable_|tendstoLocallyUniformlyOn_ftl2|extZ|tsum_extZ|trigFT_extZ', 'none (CvS program)', 'l2-coefficient picture: summability and locally uniform convergence of the transforms'),
 (r'SpecialQ|trunc', 'none (CvS program)', 'Proposition 4.2 matrices q_{mn}, truncation to {-N..N}, parity'),
 (r'trigFT_differentiableOn|trigFT_eq_ftOn01|trigPoly_continuous|norm_kernel_le|ft_diff_le|tendstoLocallyUniformly_of_L1', 'none (CvS program)', 'FT of a trig polynomial on [0,1]: differentiability and L1-to-locally-uniform estimates'),
 (r'.', 'none (CvS program; no door consumes it)', 'CvS Thm 5.6 finite-dimensional core (shared with Finite.lean)')],
'Doubling.lean':[(r'.','none (E8 theta / level-one modular forms; no door consumes it)','E8 doubling identities for level-one Eisenstein series (E4^2=E8, E4^4=E16+c*Delta*E4, sigma_7 convolution) and the Bernoulli numerals they need')],
'Bet.lean':[
 (r'D2\.', PF+' (via Door2 Fourier form)', 'verbatim copy of Door2 section: Fourier form of the Weil form, W_x(g)=(1/pi) int cosT(g)^2 (k-2P_x)'),
 (r'bet_S2_fails|not_leakAt_of_window|energy_violation|no_uniform_leakage', PF+' (negative result)', 'the bet fails: no uniform leakage constant, S2 false at the strength S1 needs (goes to LIVE_PROOF section 8)'),
 (r'exists_photonFree_window|G0|B1|B2|bumpF|poleInt_B|M[12]_pos', PF+' (witness window)', 'explicit nonzero photon-free window (bump functions) used to refute leakage'),
 (r'photonFree_iff_S3|S3_iff_pfAt|pfAt_of_S3|S3_of_pfAt|pfAt_iff_full', PF, 'photon-free positivity at level x restated as the compensation inequality S3 at cut T>=T(x) (an equivalence, not progress)'),
 (r'pfAt_of_S1_S2|weilForm_ge_energy|Uen|Len|kappa', PF, 'S1+S2 => photon-free positivity (conditional on a leakage constant that does not exist)'),
 (r'IR_|UV_|pfAt_of_IR|weilForm_split|tendsto_', PF, 'frequency split W=IR_T+UV_T; UV tail vanishes, IR_T -> W'),
 (r'S1_|Tcut|mLow|weilKernel_ge|archKernel_ge|termK_ge|lorentz_ge|Sx|abs_primeSym|sum_.*inv_sqrt|sum_inv_sqrt', PF, 'explicit UV dominance threshold T(x) for the kernel k-2P_x (S1) and its infrared floor'),
 (r'Kpos|Kneg|sq_mul_posneg|setIntegral_posneg|weilForm_posneg|integrableOn_sqK', PF, 'positive/negative parts of the kernel; W as difference of two integrals'),
 (r'isWindow_mono|integrableOn_sq', PF, 'window / integrability housekeeping'),
 (r'.', PF, 'frequency-split bookkeeping')],
'ArgumentPrinciple.lean':[(r'.', WEILPOS+' (RH.ArgumentPrinciple.rect/bdry); feeds KappaRH.QXi_eq_zero_sum', 'argument principle on a rectangle (port of OpenAI bridge L3a): boundary integrals, one simple pole, finitely many zeros, factorisation, entire-function form')],
'Connect.lean':[
 (r'.', MAT+' / '+W+' (through pfSpan_iff_index_le_one)', 'bridge kappa<=1 (complex Hermitian form has no negative plane) => real index<=1 => photon-free span positivity of the Weil Gram matrix')],
'GramPhotonSplit.lean':[(r'.','none (supports the bridge low-bound estimates; no sealed door consumes it)','exact photon/cusp split of a Gram form (Bessel, Cauchy-Schwarz after split, low-bound exponents)')],
'HalfChain.lean':[
 (r'nonzero_of_common_signal|nonzero_of_regularized|multiplier_ne_zero|gaussianMultiplier|common_signal|signalMellin|product_identity|rpow_isBigO', 'none (zero-free-region tool for Re s>beta-margin>1/2; no door concluding RH/leaf)', 'zero-freeness of a regularised L from a signal bound plus a Mellin identity'),
 (r'.', 'none (OpenAI 7/8 zero-free chain; margin arithmetic; no door consumes it)', 'continuation-margin arithmetic and sup/margin lemmas for the half-chain')],
'KappaRH.lean':[
 (r'visible_on_line|QXi|zerosXi|mem_zerosXi|Q.f|zeros', SYM+' (visible zeros on the line per level)', 'bare-level form of "kappa<=1 => visible zeros on the line" via the argument principle'),
 (r'hPair|conj_gamma|evLin|comb', SYM, 'symmetric-level pairing machinery (partner identity, comb, evaluation)'),
 (r'llc|urc|reflectFn', SYM, 'strip corners / reflected function for the CM-strip levels'),
 (r'.', SYM, 'KappaRH level plumbing')],
'VisibleZeros.lean':[
 (r'visible_on_line_of_noNegPlane|no_offline_of_noNegPlane|offline_pair_negPlane', SYM+' (hypothesis: visible zeros of each level on the line)', 'Sylvester step: a level with no negative plane (kappa<=1) has no visible off-line zero pair'),
 (r'.', SYM, 'Sylvester-plane algebra / zero-sum bookkeeping for visible zeros')],
'OriginalMellinRH.lean':[
 (r'riemannHypothesis_of_twisted_bound', 'NEW DOOR (not in ROUTES): RH from one-height twisted compensated prime-sum bound', 'Seth Schultz: RH from sum_{n<=x}(Lambda(n)-1)(n^{-s0}+n^{-conj s0}) = O(x^eps) for every eps at one height t'),
 (r'false_of_twisted_bound_vonMangoldt', 'none (no-go: the uncompensated twisted bound is false)', 'the pole of zeta forbids the uncompensated twisted bound with eps<1/2'),
 (r'.', 'NEW DOOR riemannHypothesis_of_twisted_bound (same file)', 'Mellin continuation of Dirichlet-series partial sums; ODE for (s-1)zeta; reflection of off-line zeros')],
'Counting.lean':[
 (r'Door2Verbatim|integrableOn_sq_primeSym', PF+' (copy of Door2 Fourier section)', 'verbatim copy of Door2 Fourier-form section'),
 (r'rh_iff_floor_ge_flips|weilForm_floor_sub_flips|weilForm_thermal|weilKernel_eq_two_thetaDeriv|integrableOn_sq_thetaDeriv', PF+' (RH <-> floor >= flips on every window)', 'Weil form = thermal floor minus prime half-flips: RH iff floor dominates flips on pole-free windows'),
 (r'\.A\.|throat|thermal|cosh|sinh|two_half_flips', 'none (interpretation layer on the sealed throat; neighbour RH.Thesis.Throat.zeta_ne_zero_of_throat_gram)', 'thermal two-point function / half-period shift identities for the throat correlator'),
 (r'\.B\.|continuous_digamma|continuousOn_digamma|continuous_archKernel|phase|theta|modExp|gamma_|polarProduct|digamma_conj|archKernel_eq_two', PF+' (kernel identity k=2 theta\')', 'Riemann-Siegel phase: archimedean kernel k = 2 theta\', continuous branch theta, polar form of Gamma'),
 (r'\.C\.|completedRiemannZeta_critical|Zr|zeta_critical|hardy|gammaAmp|gammaℝ_critical', 'none (Hardy Z / flip function on the critical line)', 'Hardy Z is real; zeros of zeta on the line = zeros of Z'),
 (r'rh_iff_strip|rh_iff_count', 'none (restatement of RH; Hub: leaf_iff_mathlibRH)', 'RH restated as a statement about zeros in the strip / counting N0(T)=N(T)'),
 (r'\.D\.|even_off_line|reflect_|N₀_le_N|zerosUpTo|onLineUpTo', 'none (zero counting; off-line zeros pair under reflection)', 'finite zero counts N,N0 and mirror pairing of off-line zeros'),
 (r'.', 'none', 'Counting-picture bookkeeping')],
'Door1.lean':[
 (r'riemannHypothesis_door1', 'RH.riemann_hypothesis statement (alternative route: widen_core replaced by S1+S2 below)', 'RH from the two open statements noNegPlane_step (S1) and ghost_approx (S2) via widenCore_of_noNegPlane_ghost'),
 (r'noNegPlane_step|ghost_approx', W+' (index half S1 / ghost half S2)', 'OPEN: the two halves of widen_core (RH-strength together)'),
 (r'noNegPlane_all|noNegPlane_two|noNegPlane_succ_iff|Aq_succ', W+' (induction on n)', 'level-independence and the n=2 base of NoNegPlane; noNegPlane_all inductive assembly (rests on S1)'),
 (r'widenCore_of_noNegPlane_ghost|noNegPlane_of_widenCore|negExists_of_ghost|noNegPlane_of_pf', W, 'decomposition of WidenCore n into index<=1 plus weak ghost (2x2 argument) and its converse'),
 (r'.', W, 'algebra of the pole-free form Aq = W - 2 M0^2 on windows')],
'Door2.lean':[
 (r'photonFree_two_three', W+' (instance n=2: widen_core 2)', 'OPEN (sorry): photon-free positivity for 2<x<=3, i.e. widen_core at n=2'),
 (r'kreinRep_of_rh', EV+' (converse direction only)', 'OPEN (sorry): RH => positive Krein representation at each level; needs the explicit formula'),
 (r'evenSectorPositive_iff_rh|evenSectorPositive_of_rh|evenSector_iff_photonFree|isWindow_of_isTest', EV+' / '+PF, 'even-sector positivity is exactly RH (and photon-free positivity): converse of the sealed sector door'),
 (r'evenSector_of_widen_core|evenSector_of_matrices|evenSector_of_kreinRep', EV+' <- '+W+' / '+MAT, 'sufficient conditions for the even-sector door (widen_core, matrices, Krein representation)'),
 (r'archKernel_zero_neg|weilKernel_zero_neg|not_kernelNonneg', PF+' (negative result)', 'pointwise kernel domination is false: weilKernel x 0 <= k(0) < 0 at every level'),
 (r'kreinRep_mono|isWindow_mono', EV, 'monotonicity in the level for the Krein representation'),
 (r'.', PF, 'Fourier form of the Weil form on windows (W_x(g)=(1/pi) int cosT^2 (k-2P_x))')],
'B_scratch.lean':[(r'.', POLYA+' (analytic input B1/B2 of the Polya flow)', 'analytic estimates making H t entire and jointly continuous (scratch copy)')],
'Door3.lean':[
 (r'door3_deBruijnNewman', POLYA+' (with realRooted_near_zero)', 'RH from Lambda<=0: applies the sealed Polya door to realRooted_near_zero (rests on sorry)'),
 (r'realRooted_near_zero', POLYA+' (its hypothesis, stated as a theorem)', 'OPEN (sorry, RH-strength = de Bruijn-Newman Lambda<=0): real-rooted times accumulate at 0'),
 (r'H_zero$', POLYA+' (B3)', 'Polya identity H 0 = Xi/4 (sorry here; proved in HZero.lean and sealed as RH.Thesis.Polya.H_zero)'),
 (r'rh_of_realRooted_times|tendstoLocallyUniformly_H', POLYA, 'real-rooted times -> 0 give RH through H_zero and joint continuity'),
 (r'rh_of_leeYangFamilyConverges', HURW+' / '+POLYA+' (Lee-Yang approximants)', 'RH from a family of Lee-Yang polynomials converging to xiLine'),
 (r'rh_of_leeYang_approximants|realZeros_of_leeYang|zeros_on_circle', POLYA+' (real-zero door)', 'Lee-Yang circle theorem into the real-zero door (copy of RealZeroDoor.lean)'),
 (r'rh_of_gram_banach_approx', BANACH+' (Q = sum of squares)', 'Banach contraction approximants made of squares: positivity hypothesis becomes free'),
 (r'rh_of_realRooted_approximants|xi_|xiLine|toT|affine_inverse', POLYA, 'real-zero door: locally uniform limit of real-rooted entire functions to xiLine gives RH'),
 (r'.', POLYA+' (analytic input B1/B2)', 'analytic estimates making H t entire and jointly continuous')],
'Door3Gas.lean':[
 (r'coupledPrimonLimit_core', HURW+' (via rh_of_coupledPrimonLimit)', 'OPEN (sorry, RH-STRENGTH: equivalent to RH by rh_iff_coupledPrimonLimit): coupled primon-gas limit'),
 (r'door3_leeYang_spine', HURW+' (alternative route; open input coupledPrimonLimit_core)', 'RH from the core sorry (ruelle_core per finite volume plus sealed Hurwitz)'),
 (r'rh_of_coupledPrimonLimit|rh_iff_coupledPrimonLimit', HURW, 'composition: ruelle_core makes each c*Z_k zero-free; sealed Hurwitz carries the limit; with unrestricted gauge the hypothesis is equivalent to RH'),
 (r'no_scalar_gauge|gauge_law', 'none (no-go for scalar gauges on ferromagnetic prime-site gases)', 'no sequence of ferromagnetic prime gases with scalar gauges converges to xi; gauge law'),
 (r'xi_even_ge|xi_unbounded|factorial_div|gammaR_nat|zeta_nat_real', 'none (feeds the no-go)', 'xi is unbounded on the even integers (copies of NoGoXi lemmas)'),
 (r'.', 'none (feeds the no-go / real-ray bound for the primon gas)', 'perturbative bounds for the ferromagnetic prime-site partition function on the real ray')],
'Gas_scratch.lean':[(r'.', 'none (scratch of Door3Gas.lean; no-go for scalar gauges)', 'ferromagnetic prime-gas real-ray bounds and gauge no-go with a local copy of isingZ')],
'Door4.lean':[
 (r'rh_of_hankel_moment_posSemidef|hankel_psd_iff_rh|rh_of_hankelLimit|rh_of_brandtZeroTrace', 'NEW DOOR (not in ROUTES): Hankel/Casimir-moment route; converse of sealed RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh', 'OPEN (sorry, RH-strength): PSD Hankel matrices of the Casimir moment sequence imply RH (the one open lemma of the Hankel route)'),
 (r'mertensSqrt_of_rh', MERT+' (converse)', 'OPEN (sorry): RH => M(x)=O(x^{1/2+eps}) (classical, needs Perron); converse of the sealed Moebius door'),
 (r'rh_of_mertensSqrt_mathlib|rh_of_thesisRH', MERT+' / RH.Hub.leaf_iff_thesisRH', 'transfer of the sealed thesis-RH doors to Mathlib\'s RiemannHypothesis'),
 (r'casimirTransfer|rh_of_casimirTransfer', CAS, 'Casimir transfer: every nontrivial zero is a limit of floor points => RH (floor is closed); converse trivial'),
 (r'casimir_|re_half_of_normSq|normSq_of_ihara|casimir_floor_of_ramanujan', CAS+' (graph Casimir floor)', 'Casimir coordinates and the Ramanujan floor C real, C>=1/4'),
 (r'hankel|isClosed_posSemidef|LevelAtoms|HankelLimit|moment_zero|logDeriv_xi|xi_ne_zero_real|summable_hadamard|archFactor|xi_eq_archFactor|brandtZeroTrace|hankelLimit', 'NEW DOOR Hankel route (sealed half: RH.Thesis.CasimirMoments.det_hankel_mem_cone_of_rh)', 'Casimir Hankel matrices: PSD at finite level, closed under limits, zero-moment = log-derivative of xi'),
 (r'.', 'NEW DOOR Hankel route (RH.Thesis.CasimirMoments)', 'Casimir/Hankel bookkeeping')],
'Ghost.lean':[
 (r'negExists_level', W+' (analytic input of the ghost half)', 'sealed as RH.GhostDigamma.negExists_level (here sorry); negative vector at every Door-1 level'),
 (r'ghost_approx_of_widenCore', W, 'WidenCore n => GhostApprox (modulo negExists_level)'),
 (r'ghost_|widenCore_|pf_of_ghost|pfq_iff|noNegPlane_of|negExists_of|ghost_imp', W, 'ghost decoded: GhostApprox iff index>=2 or (negative vector and PF); circularity of ghost_approx with WidenCore'),
 (r'.', W, 'algebra of the pole-free form Aq/Bq on windows (copies of Door1 plus the 3-window expansion)')],
'HZero.lean':[(r'.', POLYA+' (B3: Polya identity H 0 = Xi/4)', 'proof of Polya identity: theta transformation differentiated twice, Mellin/Dirichlet termwise, identity theorem (all sealed in Vendor.Nov01.Polya)')],
'Flips.lean':[
 (r'widenCore_of_dilation_galerkin|pfMat_of_nondeg_dilation|pdOn_of_dilation|pfSpan_of_dilation|index_le_one_of_dilation|exists_degenerate_of_not_pfMat|nondegAlong_of_det', W+' (conditional on NondegAlong along the dilation path)', 'AHK flip principle for windows: nondegeneracy along the dilation path from level 2 to n+1 gives PFMat / PFSpan / WidenCore'),
 (r'pfMat_iff_psdOn|pfMat_two|isWindow_dilFam|dilFam_two|isWindow_dilate|dilate_|σ_|log_eq_σ|undilate|dilFam_undilate|isWindow_undilate|comp_continuous', W, 'dilation of level-2 windows to level t and the sealed-vocabulary translation (PFMat = PSDOn of the Gram matrix)'),
 (r'realRooted_of_no_collision', 'none (degree-2 shadow of de Bruijn-Newman; neighbour '+POLYA+')', 'monic quadratic family with no double root stays real-rooted'),
 (r'.', W+' (abstract matrix lemmas, Mathlib only)', 'flip principle: along a continuous path of symmetric matrices, definiteness on c-perp is lost only through degeneracy')],
'Casimir.lean':[
 (r'rh_iff_casimir_floor', CAS+' (Mathlib zero-set form)', 'RH iff every zeta zero (non-trivial, not 1) has Casimir on the floor'),
 (r'rh_of_casimirTransfer', CAS, 'Casimir transfer => RH (variant of Door4)'),
 (r'casimir_floor_167|casimir_floor_41', CAS+' (graph Casimir floor at 167 / 41)', 'every Ihara root of a photon-free eigenvalue of B2(167) / B2(41) has Casimir on the floor'),
 (r'.', CAS, 'Casimir coordinate algebra: C(s) real and >=1/4 iff Re s=1/2')],
'FirstFailure.lean':[
 (r'rh_of_allLevels', W+' (restates widen_core as integer induction)', 'NEW small door: PFLevel n for all integer n>=2 gives RH (sealed widen_core door plus weilForm_succ_eq)'),
 (r'first_failure', W+' (minimal counterexample)', 'if RH fails there is a first integer level n>=2 where positivity holds up to n and fails at n+1 (the widening step is the contradiction still needed)')],
'KreinGuptaBleuler.lean':[
 (r'rh_iff_physical_positive', PF+' / RH.Hub.leaf_iff_photonFree', 'RH iff physical (pole-free) states have nonnegative norm at every scale (Gupta-Bleuler wording)'),
 (r'.', MAT+' (pfSpan_iff_index_le_one)', 'on a finite span with a scalar-photon ghost, positivity of physical states is index<=1')],
'Shedding.lean':[
 (r'leaf_iff_shed|zeta_eq_zero_iff_shed', 'RH.zeta_ne_zero_of_half_lt_re statement (leaf) ; none', 'leaf restated as C(s)*Lambda0(s) != 1 on Re s>1/2 (shed balance)'),
 (r'.', 'none (algebraic reformulation of the completed zeta)', 'Casimir times completed zeta is entire: xi = -1/2 C Gamma_R zeta')],
'SpecZCohomology.lean':[(r'.', HODGE+' (SpecZCohomology embeds in HodgeRealisation)', 'definite cohomology specification: W = ||U g||^2 on pole-free windows gives RH')],
'WeightDynamic.lean':[(r'.','none (Eisenstein L-functions as products of shifted zetas)','weight-k Eisenstein L = zeta(s)zeta(s-j): two copies of every zero offset by j/2; offset closes only at weight one')],
'WeilHodge.lean':[(r'.', PF+' / RH.Hub.leaf_iff_photonFree', 'Weil-Hodge index statement is photon-free positivity restated (RH iff Hodge index for the Weil form)')],
'WeilRiemannRoch.lean':[(r'.', PF+' (degenerate target)', 'first statement of the Riemann-Roch effectivity door (degenerate: any Eff works); superseded by riemannroch/RiemannRoch.lean')],
'RiemannRoch.lean':[
 (r'rh_of_weilRRQ|weilRRQ_iff_rh|nonempty_weilRRQ_iff_pfAt|physical_of_weilRRQ|posCone_subset_eff|weilRRQ_', PF+' (repaired RR effectivity WeilRRQ)', 'repaired Riemann-Roch door: WeilRRQ at every support is photon-free positivity / RH'),
 (r'rh_of_weilRR|exists_weilRR_iff_rh|physical_of_weilRR|rr_any_eff_iff_rh|rr_bot_iff|rr_vacuous|weilForm_nonneg_of_rh|WeilRR', PF+' (degenerate target WeilRR)', 'original WeilRR is degenerate: equivalent to RH for any Eff'),
 (r'h1_nonneg_iff_rh|chiW|h1W|h0W|h2W|serre_duality|h2W_eq_h0W', PF, 'Euler characteristic chi=h0-h1+h2 for windows; h1>=0 is exactly RH'),
 (r'euler_effectivity|eventually_h0_pos', 'none (abstract OpenAI mechanism)', 'positive-square effectivity: chi>0, h1>=0, h2 linear => h0>0'),
 (r'eff_pole|EffNonneg|poleMoment_autocorr|not_rr|photon_|window_hasCompactSupport_mul|poleMoment_smul|cosTransform_smul|autocorr_smul|weilForm_smul', PF+' (negative results for natural Eff classes)', 'natural effective classes satisfy eff_pole but fail rr when a sign-changing window lies in the positive cone'),
 (r'thetaR|psi_nonneg|one_le_thetaR|arakelov_rr|h0Ar|deg_le_h0Ar|h0Ar_nonneg|thetaR_S', 'none (Riemann-Roch on Spec Z, curve level, unconditional)', 'h0(d)-h0(-d)=d from the theta transformation law'),
 (r'.', PF, 'Riemann-Roch dictionary for windows')],
'Span.lean':[
 (r'free_representation_iff|free_scale_match_iff', WIN+' (their hypothesis hW is exactly W>=0)', 'a free isometry-minus-contraction representation is equivalent to nonnegativity: the Window doors\' representation hypothesis carries no content beyond W>=0'),
 (r'tolerant_gap|not_tolerant_of_window|three_sub_two_sqrt_two_gt', 'none (Brandt window transfer audit: tolerant transfer overshoots the sharp Ramanujan gap)', 'numerical gap 3-2sqrt2>1/6; tolerant Brandt window transfer is false when a window has small E'),
 (r'.', 'none (BrandtTower at 167: Eichler-weighted symmetrisation)', 'scaffold_Tm167 (formerly a thesis axiom) proved: Hermitian Hecke family with T2=S2_167')],
'SpecGraphExamples.lean':[
 (r'.', HODGE+' (SpecZCohomology examples)', 'sanity examples for the SpecGraph specification: Ramanujan 167 passes, two copies of K4 and a bound-1 variant fail, one K4 passes; specGraph_iff = photon-free positivity of a finite form')],
'PhotonFree.lean':[
 (r'leaf_of_thesisRH', 'RH.Window.leaf_of_thesisRH', 'thesis RH gives the leaf'),
 (r'.', PF+' (strictly weaker hypotheses than the sealed door)', 'stability / leaf from photon-free positivity plus a Cauchy-Schwarz payment (payment hypotheses redundant)')],
}
