import json,re,collections
ROOT='/Users/tomblackburn/Developer/rh-lean/'
names=json.load(open(ROOT+'work_scan/agent_B5/names.json'))
SKIP={'lift','farT','farS','far','meas','int','split','K_contr','ext','ext_iff'}  # structure projections / generated
DIR={ 'A4S4.lean':'cfsg','GoldenSplit.lean':'golden_icosian','IcosianData.lean':'golden_icosian','IcosianGroup.lean':'golden_icosian',
 'Core.lean':'thermo_47','Jitter.lean':'thermo_47','Packing.lean':'thermo_47','Theta.lean':'thermo_47','Tower.lean':'thermo_47',
 'BrandtGolden.lean':'connect_groups','CoxeterFrobenius.lean':'connect_groups','E8Arithmetic.lean':'connect_groups','Octavians.lean':'connect_groups','OrderLadder.lean':'connect_groups',
 'E8Fold.lean':'e8fold','E8Theta.lean':'packing','MassFormula.lean':'packing','DualCertificate.lean':'packing_mine','GeomTail.lean':'packing_mine',
 'FoldDoor.lean':'fold_door','GoldenDigamma.lean':'golden_digamma','EulerPoisson.lean':'hammer','Regroup.lean':'hammer','WeilCohnElkies.lean':'hammer','GoldenFoldVacuous.lean':'golden_fold'}
b=json.load(open(ROOT+'dag/triage/batches.json'))['B5_golden_lattice']
PATH={f.split('/')[-1]+'|'+f.split('/')[-2]:f for f in b}
def fpath(fn):
    for k,v in PATH.items():
        if k.startswith(fn+'|') and v.split('/')[-2]==DIR.get(fn,v.split('/')[-2]): return v
    # AxiomCheck
    return None
NONE='none'
PFL='RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree + RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer (PFLevel x, all x>1)'
LIVE='RH.Stitch.TransferStep.widen_core (live open input)'
HODGE='RH.HodgeRealisation.rh_of_hodgeRealisation'
GOLD='RH.Golden.zeta_ne_zero_of_goldenRH (support only)'
PENC='RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors (BrandtTower input; support only)'
CHK='work_scan/agent_B5/chk/'
rows=[]
def add(fn,thm,verdict,match,route,role,ev):
    rows.append((fpath(fn),thm,verdict,match,route,role,ev))

def rules(fn, table, default):
    for n in names[fn]:
        if n in SKIP: continue
        for pat,val in table:
            if re.fullmatch(pat,n):
                add(fn,n,*val); break
        else:
            add(fn,n,*default(n) if callable(default) else default)

# ---------- A4S4
rules('A4S4.lean',[(r'huppert_II_8_17_b.*',('IN_DAG','RH.CFSG.Glauberman.Dickson.huppert_II_8_17_b_order_twelve_four_sylow_three [Theorems.Thm_RH_CFSG_Glauberman_Dickson_...; Vendor.Oct31.Dickson]',NONE,'A4 recognition: |G|=12 with 4 Sylow-3 => G = A4 (CFSG Dickson lane)','example : type_of% intake := sealed typechecks (chk/c1.lean); dupscan IN_DAG')),
 (r'huppert_II_8_17_c.*',('IN_DAG','RH.CFSG.Glauberman.Dickson.huppert_II_8_17_c_order_twenty_four_four_sylow_three [Theorems.Thm_RH_CFSG_Glauberman_Dickson_...; Vendor.Oct31.Dickson]',NONE,'S4 recognition: |G|=24, 4 Sylow-3, trivial centre => G = S4','example : type_of% intake := sealed typechecks (chk/c1.lean); dupscan IN_DAG'))],None)

# ---------- GoldenSplit
GS='chi5 here is GoldenIcosian.chi5; `example : GoldenIcosian.chi5 = RH.Golden.chi5 := rfl` checks (chk/c2.lean), so statements transport to the sealed chi5'
rules('GoldenSplit.lean',[
 (r'fact_prime_five',('IN_DAG','RH.Golden.fact_prime_five [Definitions.Def_RH_Golden_Chi5]',NONE,'Fact (Nat.Prime 5) instance','dupscan IN_DAG; instance only')),
 (r'two_ne_zero_zmod',('IN_DAG','RH.DLadder.Four.two_ne_zero_zmod [Vendor.Nov02.DLadderFour]',NONE,'(2:ZMod q) != 0 for odd prime q','example : type_of% intake := RH.DLadder.Four.two_ne_zero_zmod typechecks (chk/c2.lean)')),
 (r'chi5_two',('IN_DAG','RH.Golden.chi5_two [Theorems.Thm_RH_Golden_chi5_two]',GOLD,'chi5(2) = -1 (2 inert in Q(sqrt5))','example : type_of% GoldenIcosian.chi5_two := RH.Golden.chi5_two typechecks (chk/c2.lean); '+GS)),
 (r'root_iff_sq5',('SPECIAL_CASE_OF','Mathlib exists_quadratic_eq_zero (+ discrim)',GOLD,'X^2=X+1 has a root mod odd q iff 5 is a square','proved in Lean from Mathlib exists_quadratic_eq_zero in 4 lines (rootsq5, lean_run_code, std axioms); same maths as OrderLadder::golden_root_iff_isSquare_five (t -> -t)')),
 (r'chi5_(apply|eq_one_iff|eq_neg_one_iff|values|five)',('NEW','',GOLD,'values of chi5 via quadraticChar','dupscan NEW; lean_local_search quadraticChar/chi5 found only RH.Golden defs; '+GS)),
 (r'chi5_nat_eq_(one|neg_one)_iff',('NEW','',GOLD,'chi5(q)=+1 iff X^2=X+1 has a root mod q, -1 iff none (splitting type of q in Z[phi]); Euler factor of Q(sqrt5) zeta','dupscan NEW; sealed RH.Golden has only chi5_two/chi5_ne_one; '+GS)),
 (r'roots_of_root|roots_distinct|not_root_two|five_double_root|five_factor',('NEW','',GOLD,'root count of X^2-X-1 mod q (2 distinct for q!=5, double root at 5, none at 2)','dupscan NEW')),
 (r'chi5_norm_ne_neg_one',('NEW','',GOLD,'a norm a^2+ab-b^2 from Z[phi] is never an inert residue (chi5 != -1)','dupscan NEW; '+GS)),
 (r'norm_form_real',('NEW','',NONE,'(a+b*phi)(a+b*phiConj) = a^2+ab-b^2','dupscan NEW')),
 (r'B2chi|mass_numerics',('NEW','',NONE,'icosian mass numerics: (5/2)*B2,chi5 = 4/5 and mass 1/120 (Eichler mass of the binary icosahedral order)','dupscan NEW; rational arithmetic'))],None)

# ---------- IcosianData / IcosianGroup
for n in ['evenPerms_even','units_length','units_nodup','units_nrd']:
    add('IcosianData.lean',n,'COPY','golden_icosian/IcosianGroup.lean::'+n+' (CANONICAL: IcosianGroup.lean is the superset; IcosianData.lean is its lines 1-46)',NONE,'120 unit icosians as explicit list (data lemma)','dupscan COPY_IN_OTHER_INTAKE; decide +kernel')
    add('IcosianGroup.lean',n,'CANONICAL','copy: golden_icosian/IcosianData.lean::'+n,NONE,'120 unit icosians as explicit list (data lemma)','dupscan COPY_IN_OTHER_INTAKE; decide +kernel')
rules('IcosianGroup.lean',[
 (r'R_.*|cv_.*|units_normSq_one|units_conj_mem',('NEW','',NONE,'embedding of the half-Z[phi] coordinates into Quaternion R for t^2=t+1 (both Galois twists); unit norm 1, closed under conj','dupscan NEW; icosian lane absent from DAG (grep Theorems/Definitions/Vendor: no icosian)')),
 (r'gens_.*|evalWord_sound|words_.*|units_word|wordR.*|Uset_.*|cv_injective_phi|R_injective_phi',('NEW','',NONE,'the 120 units form a finite subgroup of H (binary icosahedral 2I, order 120) generated by 2 elements with word certificates','dupscan NEW')),
 (r'e8norm|nrdRaw_fst|e8_twisted_trace|mulPhi.*|cv_mulPhiZ|R_mulPhi|roots_.*|phi_sum_of_two_units|R_add|R_phiOne|phi_mul_unit_in_span',('NEW','',NONE,'icosian E8: 240 roots of norm 4, E8 form = trace form twisted over Q(sqrt5), phi*x in span of units','dupscan NEW'))],
 ('NEW','',NONE,'icosian group data/closure','dupscan NEW'))

# ---------- thermo Core
rules('Core.lean',[
 (r'lcm_general',('IN_MATHLIB','Nat.Coprime.lcm_eq_mul [Mathlib.Data.Nat.GCD.Basic]',NONE,'lcm of coprime = product','example : type_of% @Thermo47.lcm_general := @Nat.Coprime.lcm_eq_mul typechecks (chk/c3b.lean)')),
 (r'cheb3_disc_values',('CANONICAL','copy: thermo_47/Jitter.lean::orbit_forms_in_Q_sqrt5',NONE,'3,7,47,2207 have disc = 5*square (3^2-4=5*1^2, ...)','dupscan COPY_IN_OTHER_INTAKE; identical statement')),
 (r'norm_q_cpow_neg',('SPECIAL_CASE_OF','Mathlib Complex.norm_cpow_eq_rpow_re_of_pos',NONE,'|q^{-s}| = q^{-Re s}','proved in 1 line from Mathlib (lean_run_code, simpa using Complex.norm_cpow_eq_rpow_re_of_pos hq (-s))')),
 (r'ihara_(closed|closed_norm|open|photon)',('NEW','',PENC,'Ihara amplitude quadratic q u^2 - lam u + 1: |u|=1/sqrt q iff lam^2<4q; real roots iff lam^2>4q; photon root u=1','dupscan NEW; sealed RH.Thesis.Ramanujan167.ihara_root_on_circle is the q=2, lam^2<=8 case (`normSq u = 1/2`), so ihara_closed generalises q (strict ineq only); not a special case of sealed')),
 (r'photon_gap|photon_gap_pos|photon_gap_int|norm_eq_inv_sqrt_iff|norm_eq_one_iff',('NEW','',PENC,'Ihara/Ramanujan edge arithmetic: (q+1)-2 sqrt q=(sqrt q-1)^2>0; |q^{-s}|=1/sqrt q iff Re s=1/2','dupscan NEW')),
 (r'lucas_.*|cheb3_.*|cheb_gt_two|forty_seven_golden|fib_values',('NEW','',NONE,'Lucas numbers / Chebyshev doubling orbit 3->7->47->2207 = phi^(2^k)+phi^-(2^k)','dupscan NEW; lean_local_search lucas: only intake Framework/*/lucas defs, nothing sealed or Mathlib')),
 (r'inv_add_inj|normalised_doubling|photonNorm.*|orbit_ne_photonNorm',('NEW','',NONE,'normalised doubling x^(2e)+x^-(2e) = (x^e+x^-e)^2-2; photonNorm of level l never equals the orbit','dupscan NEW')),
 (r'forty_seven_cubic|forty_seven_prime|phase_cycle|photon_closure|electron_short|alpha_backbone|fib_twelve|fib_squares_upto',('NEW','',NONE,'numerology arithmetic (47, 143, 429, 428, 137, Fibonacci squares) by decide/norm_num','dupscan NEW; finite numerals, no mathematical content for any route'))],None)
# ---------- Jitter
rules('Jitter.lean',[
 (r'orbit_forms_in_Q_sqrt5',('COPY','thermo_47/Core.lean::cheb3_disc_values (CANONICAL)',NONE,'orbit values have disc 5*square','dupscan COPY_IN_OTHER_INTAKE')),
 (r'two_cos_pi_div_five|two_cos_two_pi_div_five',('SPECIAL_CASE_OF','Mathlib Real.cos_pi_div_five',NONE,'2cos(pi/5)=phi, 2cos(2pi/5)=phi-1','proved in Lean from Real.cos_pi_div_five (lean_run_code, 2-3 lines)')),
 (r'goldenAngle_irrational',('SPECIAL_CASE_OF','Mathlib Real.goldenRatio_irrational',NONE,'phi-1 irrational','proved in Lean: Real.goldenRatio_irrational.sub_natCast 1 (lean_run_code)')),
 (r'goldenAngle_t_mem|goldenAngle_t_inv|golden_t_quadratic|commensurable_iff_rational',('NEW','',NONE,'golden angle t=phi-1: in (0,1), =1/phi, root of t^2+t-1, incommensurable','dupscan NEW; trivial algebra')),
 (r'redForms_.*|mem_box|classNumberOne_iff|integral_points.*|heegner_disc|second_half',('NEW','',NONE,'jitterbug family x^2+txy+y^2: Gauss-reduced forms, class number one only at t in {0,1}; integral arithmetic points','dupscan NEW; Gauss count model, not tied to Mathlib class number'))],None)
# ---------- thermo Packing
rules('Packing.lean',[
 (r'ico_inner_irrational',('IN_MATHLIB','Real.goldenRatio_irrational [Mathlib.NumberTheory.Real.GoldenRatio]',NONE,'phi irrational','example : type_of% Thermo47.ico_inner_irrational := Real.goldenRatio_irrational typechecks (chk/c3c.lean)'))],
 ('NEW','',NONE,'finite lattice-shell counts (D3/FCC kissing 12, A2 hexagonal layers, Eisenstein units, icosahedron inner products) by decide','dupscan NEW; finite integer arithmetic, serves no route'))
# ---------- Theta
rules('Theta.lean',[
 (r'E4_sq_eq_E8_upto',('NEW','',NONE,'finite check E4^2=E8 coefficients n<=14 (all-n identity not formalised)','dupscan NEW; decide +kernel; sealed RH.DLadder.thetaE8MF_eq_E4 / rE8_eq cover Theta_E8=E4 but not E4^2=E8')),
 (r'leech_shells',('NEW','',NONE,'Leech shell counts n=1..4 from E12 - 65520/691 Delta','dupscan NEW')),
 (r'sig_first|e8_shells',('NEW','',NONE,'sigma_3 first values; E8 shell counts 240,2160,6720 (numeric instances of sealed RH.DLadder.rE8_eq)','dupscan NEW; numerals only'))],None)
# ---------- Tower
rules('Tower.lean',[
 (r'sigma_prime',('IN_DAG','RH.CascadeBridge.sigma_one_prime [Vendor.Nov02.CascadeBridge]',NONE,'sigma_1(l)=l+1 for prime l','example : type_of% @Thermo47.sigma_prime := @RH.CascadeBridge.sigma_one_prime typechecks (chk/c3.lean)')),
 (r'Uc_rec|Pc_rec|Pc_eq_Uc|Pc_prod|Pc_sq|map_Pc|Pc_photon',('NEW','',NONE,'abstract Hecke chain U and power sums P over a comm ring: P_e P_e = P_2e + 2 n^e','dupscan NEW')),
 (r'T_pow_eq_aeval|Pop_eq|Pop_sq|T_sq|aeval_mulVec_eigen|Pop_photon',('NEW','',PENC,'transport of the Hecke chain / power sums to RH.BrandtTower via T_rec; photon eigenvalue l^e+1','dupscan NEW; uses sealed RH.BrandtTower defs (Definitions.Def_RH_BrandtTower_Tower)')),
 (r'cusp_gap',('NEW','',PENC,'Rayleigh gap: on photon-orthogonal w, <w,T_l w> + (sqrt l -1)^2 |w|^2 <= (l+1)|w|^2 (Deligne gap from the ramanujan field)','dupscan NEW; 3-line corollary of BrandtTower.ramanujan field')),
 (r'sigma_rec|sigma_two_pow|sigTwo.*|fermat.*|orb_values|agree_diverge|chebyshev_step_fails|forty_seven_not_sigma',('NEW','',NONE,'negative test: the Chebyshev orbit 3,7,47,2207 is not sigma_1 of 2-powers / not a photon eigenvalue (47 not a sigma_1 value)','dupscan NEW; finite numerals'))],None)
# ---------- BrandtGolden
rules('BrandtGolden.lean',[
 (r'frob167_comm',('IN_DAG','RH.Thesis.Ramanujan167.frob167_comm [Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm]',NONE,'Frobenius swap commutes with Brandt matrix B2(167)','example : type_of% intake := sealed typechecks (chk/c4.lean)')),
 (r'brandt_golden_poly_gold1',('IN_DAG','RH.Thesis.GoldenFive.brandt167_gold1 [Theorems.Thm_RH_Thesis_GoldenFive_brandt167_gold1]',NONE,'(B^2+B-1) g1 = 0','example : type_of% intake := sealed typechecks (chk/c4.lean)')),
 (r'brandt_golden_poly_gold2',('IN_DAG','RH.Thesis.GoldenFive.brandt167_gold2 [Theorems.Thm_RH_Thesis_GoldenFive_brandt167_gold2]',NONE,'(B^2+B-1) g2 = 0','example : type_of% intake := sealed typechecks (chk/c4.lean)')),
 (r'.*',('NEW','',NONE,'golden sector of B2(167): 2x2 block [[0,-1],[-1,-1]] (unit of Z[phi]), -1 eigenspace of Frobenius swap = span(g1,g2), 2 and 167 inert in Q(sqrt5), conditional golden-in-AL-plus (CuspidalFrobAL hypothesis quoted, not proved)','dupscan NEW; extends sealed GoldenFive/Ramanujan167 rows'))],None)
# ---------- CoxeterFrobenius
rules('CoxeterFrobenius.lean',[(r'.*',('NEW','',NONE,'E197 Frobenius traces at first 10 primes + a_59, #E(F_167) recomputed by decide +kernel; Coxeter-pair products 7,9,-12,16 (file itself: numerology until a mechanism is given)','dupscan NEW'))],None)
# ---------- E8Arithmetic
rules('E8Arithmetic.lean',[
 (r'coxE8_pow_thirty',('IN_DAG','RH.Thesis.GoldenFive.coxE8_pow_thirty [Theorems.Thm_RH_Thesis_GoldenFive_coxE8_pow_thirty]',NONE,'Coxeter element of E8 has C^30=1','example : type_of% intake := sealed typechecks (chk/c5.lean)')),
 (r'goldE8_eq',('IN_DAG','RH.Thesis.GoldenFive.goldE8_eq [Theorems.Thm_RH_Thesis_GoldenFive_goldE8_eq]',NONE,'goldE8 = C^6 + C^24','example : type_of% intake := sealed typechecks (chk/c5.lean)')),
 (r'goldE8_golden_conceptual',('IN_DAG','RH.Thesis.GoldenFive.goldE8_golden [Theorems.Thm_RH_Thesis_GoldenFive_goldE8_golden]',NONE,'goldE8^2+goldE8-1=0 (conceptual proof)','example : type_of% intake := sealed typechecks (chk/c5.lean)')),
 (r'cartanE8_symm|coxE8_isometry',('COPY','e8fold/E8Fold.lean::<same name> (CANONICAL)',NONE,'Cartan matrix symmetric / Coxeter element is an isometry','dupscan COPY_IN_OTHER_INTAKE')),
 (r'coxE8_pow_six_order_five',('COPY','e8fold/E8Fold.lean::c6_pow_five (CANONICAL)',NONE,'(C^6)^5 = 1','dupscan COPY_IN_OTHER_INTAKE')),
 (r'coxE8_phi30',('CANONICAL','copy: plans_2026-11-03/sheet_swap/SheetSwap.lean::coxE8_phi30 (B6 file, a larger mixed file)',NONE,'C^8+C^7-C^5-C^4-C^3+C+1 = 0 (Phi_30(C)=0)','dupscan COPY_IN_OTHER_INTAKE; dedicated file is the source')),
 (r'isSquare_natCast_zmod5',('NEW','',NONE,'squares mod 5','decide')),
 (r'mckay_.*',('NEW','',NONE,'affine D4/E6/E7/E8 Cartan matrices kill mark vectors, sum of marks^2 = 8,24,48,120 (McKay numerals)','dupscan NEW; McKay theorem itself not formalised')),
 (r'cunningham_.*|chain_335|golden_roots_along_chain|fib_ranks_chain|prime_mod_thirty_mem|h4_.*|seven_mul_h4|coprime_mod_thirty',('NEW','',NONE,'primes mod 30 = E8 exponent classes; H4 classes iff p=+-1 mod 5; Cunningham chain 41->83->167 terminates; golden root along the chain','dupscan NEW; elementary number theory'))],
 ('NEW','',NONE,'E8 Coxeter element: order exactly 30, char poly = cyclotomic 30, eigenvalues zeta^m (m coprime 30), exponents = units mod 30, goldE8 self-adjoint and commuting','dupscan NEW; lean_local_search coxE8/cyclotomic found only intake'))
# ---------- Octavians
rules('Octavians.lean',[],('NEW','',NONE,'octonion algebra from the thesis cross product (8-square identity, Fano plane |Aut|=168, not associative), 240 unit octavians = E8 roots with Cartan Gram, Coxeter element permutes them in orbits of size 30','dupscan NEW; lean_local_search Octonion: no hit in Mathlib or the DAG (index warming, so weak evidence of absence)'))
# ---------- OrderLadder
rules('OrderLadder.lean',[
 (r'golden_trace_of_order_five',('IN_DAG','RH.Thesis.GoldenFive.golden_trace_of_order_five [Theorems.Thm_RH_Thesis_GoldenFive_golden_trace_of_order_five]',NONE,'det 1, A^5=1, A!=1 => tr^2+tr-1=0','example : type_of% @intake := @sealed typechecks (chk/c7.lean)')),
 (r'isSquare_five_iff_mod_five',('SPECIAL_CASE_OF','Mathlib ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one',NONE,'5 is a square mod p iff p = +-1 mod 5','file proof is the Mathlib quadratic-reciprocity lemma + a decide over ZMod 5 (read; compiles, std axioms)')),
 (r'golden_root_iff_isSquare_five',('SPECIAL_CASE_OF','Mathlib exists_quadratic_eq_zero / discrim',NONE,'t^2+t-1 has a root mod p iff 5 is a square','same 4-line argument as the Lean-checked rootsq5 (x^2=x+1 form), t = -x')),
 (r'golden_of_order_five|golden_hecke_projective|a5_image_golden.*|golden_root_of_quartic|galoisImage_cases_Q_golden|E197_.*|exists_order_five_alt|exists_order_five_zmod_iff|golden_root_zmod_iff|golden_root_iff_mod_thirty',('NEW','',NONE,'A5 clause of the sealed galoisImage_cases: an order-5 image forces a golden root mod l, hence l=5 or 5 | l^2-1 (l = +-1 mod 5); instance E197','dupscan NEW; imports Vendor.Oct31.GaloisDickson_wave2 / CMOrders (exist in DAG)')),
 (r'.*',('NEW','',NONE,'order ladder: x^2=t x-d => x^n scalar forces t^2/d in {1,2,3,golden pair}; quaternion/SL2 versions; no order-5 element over Q; icosian5 of order 5; CM orders at 167','dupscan NEW'))],None)
# ---------- E8Fold
rules('E8Fold.lean',[
 (r'goldE8_eq',('IN_DAG','RH.Thesis.GoldenFive.goldE8_eq [Theorems.Thm_RH_Thesis_GoldenFive_goldE8_eq]',NONE,'goldE8 = C^6+C^24','example : type_of% intake := sealed typechecks (chk/c6.lean)')),
 (r'goldE8_golden',('IN_DAG','RH.Thesis.GoldenFive.goldE8_golden [Theorems.Thm_RH_Thesis_GoldenFive_goldE8_golden]',NONE,'goldE8^2+goldE8-1=0','example : type_of% intake := sealed typechecks (chk/c6.lean)')),
 (r'coxE8_pow_thirty',('IN_DAG','RH.Thesis.GoldenFive.coxE8_pow_thirty [Theorems.Thm_RH_Thesis_GoldenFive_coxE8_pow_thirty]',NONE,'C^30=1','example : type_of% intake := sealed typechecks (chk/c6.lean)')),
 (r'gR_golden',('CANONICAL','copies: golden_digamma/GoldenDigamma.lean::gR_sq, sheet_swap/SheetSwap.lean::GD.gR_sq',NONE,'real form gR*gR = 1 - gR','dupscan COPY_IN_OTHER_INTAKE')),
 (r'goldE8_trace',('CANONICAL','copy: golden_digamma/GoldenDigamma.lean::goldE8_trace',NONE,'tr goldE8 = -4','dupscan COPY_IN_OTHER_INTAKE')),
 (r'coxE8_isometry|cartanE8_symm',('CANONICAL','copy: connect_groups/E8Arithmetic.lean::<same name>',NONE,'Cartan matrix symmetric / C is an isometry','dupscan COPY_IN_OTHER_INTAKE; E8Fold is the larger file')),
 (r'c6_pow_five',('CANONICAL','copy: connect_groups/E8Arithmetic.lean::coxE8_pow_six_order_five',NONE,'(C^6)^5=1','dupscan COPY_IN_OTHER_INTAKE')),
 (r'roots_.*|rootCodes_.*|enc_decode_roots|mem_roots_iff|decode_enc|digit_aux|simple_mem_roots|enc_injOn_roots|c(5|6|10|15)_roots_orbits',('NEW','',NONE,'the 240 E8 roots as an explicit set (norm 2, closed under reflections, negation, Coxeter element); orbit counts 48/40/80/120','dupscan NEW; decide +kernel')),
 (r'.*',('NEW','',NONE,'E8 -> H4 fold: C^6 has order 5, no fixed vector, all orbits of size 5; G=C^6+C^24 has eigenspaces 1/phi and -phi of dim 4, complementary; roots project to two shells 1+-sqrt5/5, 120 each, ratio phi^2','dupscan NEW; fold is the classical Moody-Patera E8->H4, here kernel-checked'))],None)
# ---------- E8Theta
SUP='superseded in the DAG by sealed RH.DLadder.thetaE8MF_eq_E4 / rE8_eq / RH.E8Hodge.e8_roots_card (Theta_E8=E4, r(n)=240 sigma_3(n), 240 roots); definitions differ (e8Count vs rE8/E8Hodge) so the link is NOT Lean-checked'
rules('E8Theta.lean',[
 (r'cuspForm_weight4_eq_zero',('SPECIAL_CASE_OF','Mathlib CuspForm.rank_eq_zero_of_weight_lt_twelve',NONE,'no weight-4 level-1 cusp forms','file proof is the one line rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve ..); compiles, std axioms')),
 (r'weight4_eq_smul_E4',('SPECIAL_CASE_OF','Mathlib ModularForm.levelOne_weight_four_rank_one / sub_smul_isCuspForm',NONE,'weight-4 level-1 form = a0 * E4','file proof ~10 lines from Mathlib lemmas; compiles, std axioms')),
 (r'E4_coeff',('SPECIAL_CASE_OF','Mathlib EisensteinSeries.E_qExpansion_coeff (k=4)',NONE,'a_n(E4)=240 sigma_3(n)','file proof: E_qExpansion_coeff (k:=4) + bernoulli 4 = -1/30 by decide; compiles')),
 (r'weight4_coeff',('NEW','',NONE,'weight-4 level-1 form has a_n = a0 * 240 sigma_3(n)','dupscan NEW; derived from the two lemmas above; '+SUP)),
 (r'E4_coeff_FLT|eisenstein4_coeff_eq_sigma',('NEW','',NONE,'FLT vendored eisenstein4 coefficients = Mathlib E4 = 240 sigma_3(n)','dupscan NEW; uses Vendor.FLT.Theorems.Thm_ModularCurve_qExpansion_E4_eq_map_eisenstein4')),
 (r'e8Count_zero|e8Count_one|e8RootsDbl_card|e8Count_one_eq_sigma',('SPECIAL_CASE_OF','RH.DLadder.rE8_eq (n=1) / RH.E8Hodge.e8_roots_card',NONE,'#E8 vectors of norm 0 / 2 (=240) via kernel enumeration in doubled coordinates','UNCHECKED link: '+SUP)),
 (r'e8_theta_eq_E4_of_modular',('SPECIAL_CASE_OF','RH.DLadder.thetaE8MF_eq_E4 (+ rE8_eq)',NONE,'IF the E8 theta is a weight-4 form f THEN f=E4 and e8Count n = 240 sigma_3(n)','conditional (hypothesis H = modularity); the sealed theorem proves modularity unconditionally; UNCHECKED link: '+SUP))],None)
# ---------- MassFormula
rules('MassFormula.lean',[
 (r'massSum167',('IN_DAG','RH.Thesis.Ramanujan167.mass167_sum [Theorems.Thm_RH_Thesis_Ramanujan167_mass167_sum]',NONE,'sum of Eichler weights at 167 = 83','example : type_of% intake := sealed typechecks (chk/c8.lean)')),
 (r'rowSum167',('IN_DAG','RH.Thesis.GoldenFive.brandt167_row_sum [Theorems.Thm_RH_Thesis_GoldenFive_brandt167_row_sum]',NONE,'B2(167)*1 = 3*1 (photon)','example : type_of% intake := sealed typechecks (chk/c8.lean)')),
 (r'selfAdjoint167',('IN_DAG','RH.Thesis.Ramanujan167.brandt167_selfAdjoint [Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_selfAdjoint]',NONE,'diag(mass)*B2(167) symmetric','example : type_of% intake := sealed typechecks (chk/c8.lean)')),
 (r'.*',('NEW','',NONE,'Eichler mass formula sum 1/|Aut| = (p-1)/24 and photon/self-adjointness data at p=41,83 (and 167 via sealed defs); Frobenius-swapped pairs 0,1,2; Ogg Monster-prime membership as data','dupscan NEW; kernel arithmetic on sealed Cert41/Cert83 defs; data for existing Brandt rows, no door'))],None)
# ---------- DualCertificate / GeomTail
rules('DualCertificate.lean',[],('NEW','',NONE,'abstract Delsarte/Cohn-Elkies dual-certificate step: kernel positive on average, nonpositive off-diagonal, bounded diagonal => |C| <= d/a0 (file: analogy only, presupposes the points)','dupscan NEW; lean_local_search Delsarte: no hit (index warming)'))
rules('GeomTail.lean',[],('NEW','',NONE,'geometric tail bounds for sum (n+1)^k q^n (ratio <= 1/2 => tail <= 2*first term); ported from Math Inc. Sphere-Packing-Lean; utility for truncating theta/q-series/digamma-series certificates','dupscan NEW; lean_leanfinder (tail of geometric series with polynomial coefficient) gives only Nat.geom_sum_* hits, no ratio-tail theorem'))
# ---------- FoldDoor
for n in names['FoldDoor.lean']:
    if n in SKIP: continue
    rh = n in ('rh_of_rungDefinite','rh_of_foldStep','foldStep_iff_rh')
    role={'rh_of_rungDefinite':'RH from (forall D in (2,4], RungDefinite D)','rh_of_foldStep':'RH from the named Prop FoldStep (RH-strength)','foldStep_iff_rh':'FoldStep <-> RiemannHypothesis (the fold step is exactly RH)'}.get(n,'fold-door lemma (rung function zeta(w)zeta(w-D/2+1), spin axis (D-1)/2, midpoint D/4)')
    add('FoldDoor.lean',n,'COPY','plans_2026-11-03/fold_orbits/FoldOrbits.lean::'+n+' (CANONICAL; FoldOrbits copies FoldDoor verbatim then extends)', 'FoldStep <-> RH (circular; not an independent route)' if rh else NONE, role,'dupscan COPY_IN_OTHER_INTAKE; FoldOrbits header: "copied verbatim from fold_door/FoldDoor.lean"')
# ---------- GoldenDigamma
ss_copies=set("sqrt5_sq cos_two_pi_div_five cos_four_pi_div_five cos_two_pi_div_five_phi cos_four_pi_div_five_phi imageSum_five phi_inv_eq phi_eq_sqrt harmonic_denominator D_pos sub_alpha_ne sub_beta_ne harmonic_golden_pair imageSum_five_rational imageSum_five_orbits gR_golden gR_trace resAB1 resAB2 resolvent_trace imageSum_five_eq_resolvent_trace".split())
for n in names['GoldenDigamma.lean']:
    if n in SKIP: continue
    if n=='goldE8_golden':
        add('GoldenDigamma.lean',n,'IN_DAG','RH.Thesis.GoldenFive.goldE8_golden [Theorems.Thm_RH_Thesis_GoldenFive_goldE8_golden]',NONE,'goldE8^2+goldE8-1=0','example : type_of% intake := sealed typechecks (chk/c9.lean)'); continue
    if n=='gR_sq':
        add('GoldenDigamma.lean',n,'COPY','e8fold/E8Fold.lean::gR_golden (CANONICAL; also SheetSwap.GD.gR_sq)',NONE,'gR*gR = 1 - gR','dupscan COPY_IN_OTHER_INTAKE'); continue
    if n=='goldE8_trace':
        add('GoldenDigamma.lean',n,'COPY','e8fold/E8Fold.lean::goldE8_trace (CANONICAL)',NONE,'tr goldE8=-4','dupscan COPY_IN_OTHER_INTAKE'); continue
    if re.match(r'gauss_|digamma_.*_of_gauss|gaussMain|GaussDigamma',n): role='Gauss digamma theorem at q=5 as a named Prop (Mathlib has none); log-sin part reduces to -log sin(pi/5) -+ phi^(+-1) log phi'
    elif re.match(r'ellipticKernel_',n): role='closed form of the (2,3,n) elliptic kernel in r-space (n=3,4,5,6); phi is the ratio of the two weights at n=5'
    elif re.match(r'imageSum_|harmonic|resolvent|resAB|gR_|trace_square|ladder_s|s_five|golden_iff|D_pos|sub_',n): role='order-5 harmonic pair {phi^-1,-phi} of the elliptic image sum; imageSum 5 x = cosh(x/2)/10 * tr (c - G/2)^-1 with G the E8 golden operator'
    elif re.match(r'periods_|zeta5|frobenius',n): role='zeta_5 Gauss periods are phi^-1 and -phi; Frobenius at 2 swaps them'
    else: role='cosines/sines of pi/5 through phi, rationality of harmonics for n=3,4,6'
    if n in ss_copies:
        add('GoldenDigamma.lean',n,'CANONICAL','copy: plans_2026-11-03/sheet_swap/SheetSwap.lean::GD.'+n+' (verbatim block, SheetSwap is B6)',NONE,role,'dupscan COPY_IN_OTHER_INTAKE; GoldenDigamma has 74 decls vs 27 copied into SheetSwap.GD')
    else:
        add('GoldenDigamma.lean',n,'NEW','',NONE,role,'dupscan NEW; not in SheetSwap.GD by name; Mathlib has digamma only at 1 and 1/2 (file note); no sealed digamma at rational p/5')
# ---------- EulerPoisson / Regroup
for n in names['EulerPoisson.lean']:
    add('EulerPoisson.lean',n,'COPY','hammer/WeilCohnElkies.lean::'+n+' (CANONICAL; WeilCohnElkies contains this whole file)',NONE,'Poisson kernel / tower sum of one prime power-series','dupscan COPY_IN_OTHER_INTAKE; same namespace layout, WeilCohnElkies is the superset')
for n in names['Regroup.lean']:
    add('Regroup.lean',n,'COPY','hammer/WeilCohnElkies.lean::'+n+' (CANONICAL; WeilCohnElkies contains this whole file)',NONE,'von Mangoldt regrouping sum_n Lambda(n)F(n) = sum_p sum_k log p F(p^k)','dupscan COPY_IN_OTHER_INTAKE')
# ---------- WeilCohnElkies
WCE='dupscan NEW; compiled std axioms'
def route_rh(n): return PFL
rules('WeilCohnElkies.lean',[
 (r'integrable_window_cos',('IN_DAG','RH.ConnectWeil.int_cos [Vendor.Nov01.ConnectWeil]',NONE,'g(w)cos(tau w) integrable for a window','#check shows identical statement (chk/c10.lean); dupscan IN_DAG')),
 (r'cosTransform_add_win',('IN_DAG','RH.ConnectWeil.cosTransform_add [Vendor.Nov01.ConnectWeil]',NONE,'cosTransform (f+g) = sum','example : type_of% intake := @RH.ConnectWeil.cosTransform_add accepted (defeq, f+g vs fun w=>..) (chk/c11.lean)')),
 (r'cosTransform_smul',('CANONICAL','copies: plans_2026-11-03/companion/Companion.lean (B6), plans_2026-11-03/fill/FillM3M7.lean (B1)',NONE,'cosTransform (c*f) = c*cosTransform f','dupscan COPY_IN_OTHER_INTAKE; trivial; file whichever is filed first')),
 (r"sqrt_pow_eq'",('CANONICAL','copies: companion/Companion.lean::sqrt_pow_eq, widen_prime/WidenPrime.lean::sqrt_pow_eq',NONE,'sqrt(x^k)=sqrt(x)^k (x>=0)','dupscan COPY_IN_OTHER_INTAKE; Mathlib: Real.sqrt_pow unknown constant, exact? fails')),
 (r'hodgeRealisation_of_density',('CANONICAL','copy: hammer/HodgeOfDensity.lean::hodgeRealisation_of_density (B3 file; WeilCohnElkies contains it plus the magic certificates)',HODGE,'positive spectral density rho_x reading weilForm on photon-free windows => Nonempty HodgeRealisation (iff RH, sealed rh_iff_nonempty_hodgeRealisation)','dupscan COPY_IN_OTHER_INTAKE; concludes Nonempty HodgeRealisation = RH-equivalent; std axioms')),
 (r'integrableOn_pair',('CANONICAL','copy: hammer/HodgeOfDensity.lean::integrableOn_pair (B3)',HODGE,'integrability of f^ h^ rho over (0,inf) for windows','dupscan COPY_IN_OTHER_INTAKE')),
 (r'poissonK_le',('SPECIAL_CASE_OF','Mathlib re_herglotzRieszKernel_le (Mathlib.Analysis.Complex.Poisson)',PFL,'Poisson kernel <= (1+r)/(1-r) (Harnack upper)','proved in Lean from Mathlib via poissonK r th = poissonKernel 0 r (exp(i th)) (lean_run_code, std axioms); copy: EulerPoisson.lean')),
 (r'le_poissonK',('SPECIAL_CASE_OF','Mathlib le_re_herglotzRieszKernel (Mathlib.Analysis.Complex.Poisson)',PFL,'Poisson kernel >= (1-r)/(1+r) (Harnack lower)','proved in Lean from Mathlib likewise; copy: EulerPoisson.lean')),
 (r'poissonK_pos',('SPECIAL_CASE_OF','le_poissonK (itself Mathlib-derived) + positivity of (1-r)/(1+r)',PFL,'Poisson kernel > 0','follows in one line from le_poissonK; copy: EulerPoisson.lean')),
 (r'poisson_denom_pos',('CANONICAL','copy: hammer/EulerPoisson.lean::poisson_denom_pos',PFL,'1-2r cos th + r^2 > 0 for 0<=r<1','dupscan COPY_IN_OTHER_INTAKE; nlinarith one-liner')),
 (r'hasSum_tower',('CANONICAL','copy: hammer/EulerPoisson.lean::hasSum_tower',PFL,'sum_k r^(k+1) cos((k+1)th) = (P_r(th)-1)/2: one prime power-tower is a Poisson kernel','dupscan COPY_IN_OTHER_INTAKE; Mathlib poissonKernel has no Fourier-series lemma (read)')),
 (r'vonMangoldt_regroup|vonMangoldt_eq_double_sum',('CANONICAL','copy: hammer/Regroup.lean::<same name>',PFL,'regroup sum_n Lambda(n)F(n) by primes/powers','dupscan COPY_IN_OTHER_INTAKE')),
 (r'riemannHypothesis_of_magic2|riemannHypothesis_of_magicE|riemannHypothesis_of_magicP',('NEW','',PFL+' [adds a new door]','RH from a certificate Nonempty(WeilMagicX x) at every x>2 (below 2 sealed B2.photonFree_le_two)','RH-CONCLUDING. dupscan NEW; no sealed Weil-magic row (grep); std axioms; proof = pfLevel_of_magicX + sealed zeta_ne_zero_of_photonFree/B2')),
 (r'riemannHypothesis_of_magicP_hodge',('NEW','',HODGE+' [adds a new door]','RH from Nonempty(WeilMagicP x) at every x>1 via a built HodgeRealisation','RH-CONCLUDING. dupscan NEW; std axioms')),
 (r'hodgeRealisation_of_magicP',('NEW','',HODGE,'certificates at every level build the compact square: Nonempty HodgeRealisation (iff RH)','HODGE-CONCLUDING (iff RH). dupscan NEW; std axioms')),
 (r'pfLevel_of_magic.*',('NEW','',PFL,'a Weil magic certificate at level x proves PFLevel x (photon-free positivity at level x)','dupscan NEW; std axioms')),
 (r'fullLevel_succ_of_domination|fullLevel_of_domination|step_domination_eventually|isWindow_comp_mul|integrableOn_sq_full|abs_photonK_le|abs_primeSumK_le',('NEW','',LIVE,'recursive step in kernel form: FullLevel n and a domination (1-eps)*M <= K+2*photon + far frequencies => FullLevel (n+1); domination proved only for tau>=tau1 (large frequency)','dupscan NEW; adjacent to widen_core (weilForm n g>=0 for g window n+1 under PFLevel n) but a different statement shape; does not close it')),
 (r'chebyshev_slice|photonK_zero|Ex_zero|Ex_zero_tendsto_atBot',('NEW','',PFL,'coherent mode tau=0: E_x(0)=k(0)-sum 2 log p/(sqrt p-1) -> -infinity with the level (sum 1/p diverges), so every certificate must cancel it by the glue/photon term','dupscan NEW; negative-direction information on the magic route')),
 (r'.*',('NEW','',PFL,'Weil-magic route plumbing: weilForm = (1/pi) int g^2 K_x on photon-free windows; windows cannot see frequencies beyond log x (spectral_*_far, autocorr_eq_zero_of_far); Euler-completed kernel Ex; photon kernel reads the pole','dupscan NEW; compiled, std axioms'))],None)
# ---------- GoldenFoldVacuous
rules('GoldenFoldVacuous.lean',[
 (r'golden_fold_hyps_of_nonneg',('NEW','',"RH.Window.zeta_ne_zero_of_golden_fold",'weilForm>=0 on windows => the sealed golden-fold hypotheses hold (A=sqrt weilForm, K=0): phi does no work','dupscan NEW; I also proved the converse in Lean (hypotheses of the sealed door => weilForm>=0; lean_run_code, std axioms), so the sealed door RH.Window.zeta_ne_zero_of_golden_fold is EQUIVALENT to Weil positivity on windows')),
 (r'zeta_ne_zero_of_linearGoldenFold',('NEW','','RH.Window.zeta_ne_zero_of_golden_fold (linear A, K) [adds a new door]','zeta(s)!=0 for Re s>1/2 from F : LinearGoldenFold Hp Hm (linear A x, linear K x, |K v|<=phi^-1|v|, weilForm = |A g|^2-|K A g|^2 on windows)','CONCLUDES zeta s != 0 on Re s>1/2. dupscan NEW; std axioms; non-vacuity (existence of a linear fold) not established: weilForm positive does not by itself give linear A,K'))],None)

# ---------- CohnElkiesBesideWeil (not compiled by the scan; 6 of 7 compiled here in scratch)
CE='intake/raw/plans_2026-11-01/packing/CohnElkiesBesideWeil.lean'
def addce(t,v,m,r,ro,ev): rows.append((CE,t,v,m,r,ro,ev))
addce('cohnElkies_lp','NEW','',NONE,'Cohn-Elkies LP bound from CohnElkiesAdmissible f (sphere packing density <= f(0)/F f(0) * vol B(1/2))','NOT COMPILED: needs SpherePacking.CohnElkies.LPBound (port not built); decided by reading. dupscan skipped. Analogy only, no theorem links it to Weil positivity (file header)')
addce('weilPositive_iff','SPECIAL_CASE_OF','RH.Thesis.StabilityHypothesis (Definitions.Def_RH_Thesis_WeilForm)',NONE,'WeilPositive <-> StabilityHypothesis (Iff.rfl)','#print StabilityHypothesis = the same body (lean_run_code); Iff.rfl; sealed Hub.leaf_iff_stability gives the RH link')
addce('window_continuous','SPECIAL_CASE_OF','IsWindow.smooth (structure field)',NONE,'a window is continuous','hg.smooth.continuous accepted by lean_run_code')
addce('window_hasCompactSupport','IN_DAG','RH.Thesis.Base.window_hasCompactSupport [Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport] (also RH.Thesis.CC.window_hasCompactSupport)',NONE,'a window has compact support','example ... := RH.Thesis.Base.window_hasCompactSupport hg accepted (lean_run_code)')
addce('cosTransform_autocorr_of_even','NEW','',"RH.Thesis.Hammer-adjacent: weilForm as functional of autocorr (no door)",'cosine transform of the autocorrelation of an even compactly supported g is (cosTransform g)^2','Compiled in scratch with the SpherePacking imports removed (chk/ce.lean, std axioms); grep Theorems/Vendor: no sealed cosTransform (autocorr ..) row; sealed LevyEnergy.autocorr_eq_spectral_real is the inverse direction')
addce('cosTransform_autocorr_nonneg','NEW','',NONE,'cosine transform of an autocorrelation is >= 0','compiled in scratch (chk/ce.lean, std axioms); one-line corollary of the previous')
addce('weilForm_eq_autocorr','NEW','',NONE,'weilForm x g = 2 M0^2 + (1/pi) int cosTransform(autocorr g) * archKernel - 2 primeComb (Fourier side f^ = g^^2 >= 0)','compiled in scratch (chk/ce.lean, std axioms)')
# AxiomChecks
for p,dsc in [('intake/raw/plans_2026-11-02/sphere_packing/check/AxiomCheck.lean','#print axioms script for the ported SpherePacking headline (MainTheorem, E8Packing_density, LinearProgrammingBound, magic functions)'),('intake/raw/plans_2026-11-02/sphere_packing_mathinc/check/AxiomCheck.lean','#print axioms script for the Math Inc. SpherePacking port (Dim8 MainTheorem, magic function a/b/g, scaledMagic)')]:
    rows.append((p,'(no declarations)','NO_THEOREMS','',NONE,dsc,'file contains only #print axioms commands; not compiled (imports SpherePacking); nothing to file'))

hdr='file\ttheorem\tverdict\tmatch\troute\trole\tevidence'
with open(ROOT+'dag/triage/B5_golden_lattice.tsv','w') as f:
    f.write(hdr+'\n')
    for r in rows:
        assert r[0], r
        f.write('\t'.join(x.replace('\t',' ').replace('\n',' ') for x in r)+'\n')
c=collections.Counter(r[2] for r in rows); print(len(rows),c)
perfile=collections.defaultdict(collections.Counter)
for r in rows: perfile[r[0].split('plans_')[1]][r[2]]+=1
for k,v in perfile.items(): print(k,dict(v))
