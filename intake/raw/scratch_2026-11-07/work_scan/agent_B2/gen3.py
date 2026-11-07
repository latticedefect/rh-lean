import sys,re,json,collections
sys.path.insert(0,'.')
exec(open('gen2.py').read().split('# part tables')[0])
rowsout=[]
FDn='plans_2026-11-05/hammer/DeBruijnWired.lean::RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.'
M13n='plans_2026-11-05/hammer/DeBruijnWired.lean::RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.'
# Connect
CO={
 'H_zero_eq_zero_iff':('COPY',FDn+'H_zero_eq_zero_iff','zeros of H 0 = nontrivial zeros 1/2+iz','dupscan COPY (FillDeBruijn, FillM13); exact? against Mathlib+Theorems found no sealed version'),
 "near_line_of_zero_free'":('COPY',FDn+'near_line_of_zero_free',"zero-free Re s>θ ⇒ zeros within θ-½ of line (sealed IsNontrivialZero)",'dupscan COPY (DeBruijnLadder, FillDeBruijn); text-identical statement'),
 'stripAt_zero_of_zero_free':('SPECIAL_CASE_OF',FDn+'stripAt_zero_of_zero_free','zero-free Re s>θ ⇒ every zero z of H 0 has |Im z| ≤ θ-½','checked in Lean: `RH.Plans.FillDeBruijn.stripAt_zero_of_zero_free hzf z hz` has this type (StripAt unfolds)'),
 'stripAt_zero_of_sevenEighths':('SPECIAL_CASE_OF',FDn+'stripAt_zero_of_zero_free','OpenAI 7/8 ⇒ zeros of H 0 within 3/8','checked in Lean: FD stripAt_zero_of_zero_free at θ=7/8 then linarith'),
 'StripAt':('COPY',FDn+'StripAt','def: zero strip of H t','checked in Lean: Iff.rfl with FD StripAt'),
 'realRooted_iff_stripAt_zero':('COPY',FDn+'realRooted_iff_stripAt_zero','RealRooted t ↔ StripAt t 0','dupscan COPY (FillDeBruijn, DeBruijnWired); checked in Lean via FD'),
 "stripAt_zero_of_zero_free'":('COPY',FDn+'stripAt_zero_of_zero_free','zero-free Re s>θ ⇒ StripAt 0 (θ-½)','dupscan COPY (FillDeBruijn, DeBruijnWired)'),
 'realRooted_zero_iff_rh':('COPY',M13n+'realRooted_zero_iff_rh','RealRooted 0 ↔ RiemannHypothesis (⇒ via sealed rh_of_realRooted_near_zero with t=0)','dupscan COPY (FillM13 B1, DeBruijnWired)'),
 'DeBruijnTransfer':('NEW','','def: de Bruijn transfer as named Prop (StripAt 0 δ → ∀ t ≥ δ²/2, RealRooted t)','def; content for δ≥0 is proved by DW::FillDeBruijn.deBruijnStrip_at_zero, so the named hypothesis is dead weight'),
 'realRooted_of_zero_free_of_transfer':('NEW','','conditional ladder: zero-free Re s>θ + DeBruijnTransfer(θ-½) ⇒ RealRooted t for t ≥ (θ-½)²/2','dupscan NEW; superseded by unconditional DW::FillDeBruijn.realRooted_of_zero_free (which needs 1/2 ≤ θ); recommend SKIP'),
 'realRooted_of_sevenEighths_of_transfer':('SPECIAL_CASE_OF',FDn+'realRooted_of_sevenEighths','OpenAI 7/8 ⇒ RealRooted t for t ≥ 9/128 (conditional on transfer)','checked in Lean: follows from FD realRooted_of_sevenEighths ignoring the transfer hypothesis'),
}
for n,d in sdict('Connect.lean').items():
    sh=n.split('.')[-1]
    v,m,role,ev=CO[sh]
    ax=axs('CO',n) if d['kind']=='theorem' else 'def'
    add('Connect.lean',n,v,m,ROUTE_B,role,f"{ev}; axioms {ax}")
DL={
 'IsNontrivialZero':('IN_DAG','RH.Thesis.IsNontrivialZero (Definitions.Def_RH_Thesis_Zeros)','def: nontrivial zero ζ s=0 ∧ 0<re<1 (defeq to sealed def)','definition literally identical to the sealed def'),
 'zeta_one_sub_eq_zero':('SPECIAL_CASE_OF','RH.Thesis.MoebiusDoor.nontrivialZero_one_sub (Theorems.Thm_RH_Thesis_MoebiusDoor_nontrivialZero_one_sub)','functional equation sends nontrivial zeros to nontrivial zeros','checked in Lean: (nontrivialZero_one_sub h).1'),
 'near_line_of_zero_free':('COPY',FDn+'near_line_of_zero_free','zero-free Re s>θ ⇒ zeros within θ-½ of the line','checked in Lean: FD near_line_of_zero_free applies to this local IsNontrivialZero (defeq); dupscan COPY'),
 'zeros_near_line_of_sevenEighths':('SPECIAL_CASE_OF',FDn+'near_line_of_zero_free','OpenAI: ζ≠0 on Re>7/8 ⇒ |Re ρ-½| ≤ 3/8','checked in Lean: FD near_line_of_zero_free at θ=7/8, norm_num; linarith'),
 'ladder':('NEW','','numeric ladder values (θ-½)²/2 = 9/128,1/18,1/32,0','norm_num identity; dupscan NEW; serves no theorem'),
}
for n,d in sdict('DeBruijnLadder.lean').items():
    sh=n.split('.')[-1]; v,m,role,ev=DL[sh]
    ax=axs('DL',n) if d['kind']=='theorem' else 'def'
    route=ROUTE_B if sh!='ladder' else 'none'
    add('DeBruijnLadder.lean',n,v,m,route,role,f"{ev}; axioms {ax}")
# DoorDeBruijn
DDR={
 'wOf':'def: Li variable w=1-1/ρ','normSq_wOf':'‖w‖² = 1-(2Re ρ-1)/‖ρ‖²','one_lt_norm_wOf_iff':'|w|>1 ⇔ Re ρ<½ (off-line zero detector)',
 'norm_pow_sub_one_le':'‖w^k-1‖ ≤ k‖w-1‖W^k','re_one_sub_pow_le':'|Re(1-w^n)| ≤ (n+n²W^n)/‖ρ‖² (termwise bound)',
 'exists_pow_near_one':'simultaneous Dirichlet/pigeonhole: unit-modulus u_i have common n with u_i^n≈1','ZeroData':'structure: abstract zero data (ρ_i, m_i, Σ m/‖ρ‖²<∞)',
 'lam':'def: Li coefficient Σ m Re(1-w^n) for abstract zero data','finite_ball':'finitely many zeros in a ball','finite_norm_w_ge':'finitely many zeros with |w|≥s>1',
 'exists_dominant':'off-line zero ⇒ dominant |w|=r>q on finite set S','tail_estimate':'summability + tail bound for Li sum off S',
 'eventually_lt_geom':'B(n+1)^K q^n < r^n/2 eventually','re_ge_half_of_poly_lower':'abstract: poly lower bound on λ_n ⇒ all Re ρ ≥ ½',
 'lam_upper_of_near':'λ_n ≤ M - r^n/2 + O(n²q^n) along good n','re_ge_half_of_subexp_lower':'abstract: λ_n ≥ -C_b b^n ∀b>1 ⇒ all Re ρ ≥ ½',
 'lam_nonneg_of_half':'abstract: all Re ρ=½ ⇒ λ_n ≥ 0 (easy direction)','xiZeroData':'def: ξ zeros as ZeroData (uses sealed xiZeros_summable_divisor_inv_sq, Hadamard divisor)',
 'liCoeff':'def: Keiper–Li coefficient of ξ','thesisRH_of_li_poly_lower':'DOOR: ∃C K, ∀n, -C(n+1)^K ≤ λ_n ⇒ RH.Thesis.RiemannHypothesis',
 'riemannHypothesis_of_li_poly_lower':'DOOR: ∃C K, ∀n, -C(n+1)^K ≤ λ_n ⇒ Mathlib RiemannHypothesis','liCoeff_nonneg_of_thesisRH':'RH ⇒ λ_n ≥ 0 (Li easy direction)',
 'thesisRH_iff_li_poly_lower':'EQUIVALENCE: RH.Thesis.RiemannHypothesis ↔ ∃C K, ∀n, -C(n+1)^K ≤ λ_n','thesisRH_of_li_subexp_lower':'DOOR: ∀b>1 ∃C ∀n, -C b^n ≤ λ_n ⇒ RH.Thesis.RiemannHypothesis',
 'riemannHypothesis_of_li_subexp_lower':'DOOR: ∀b>1 ∃C ∀n, -C b^n ≤ λ_n ⇒ Mathlib RiemannHypothesis','thesisRH_iff_li_subexp_lower':'EQUIVALENCE: RH.Thesis.RiemannHypothesis ↔ ∀b>1 ∃C ∀n, -C b^n ≤ λ_n'}
for n,d in sdict('DoorDeBruijn.lean').items():
    if re.search(r'\.mk\.|eq_\d',n): continue
    sh=n.split('.')[-1] if not n.endswith('ZeroData.lam') else 'lam'
    sh=n.split('.')[-1]
    role=DDR.get(sh,'')
    ax=axs('DD',n) if d['kind'] in('theorem','lemma') else 'def'
    add('DoorDeBruijn.lean',n,'NEW','',ROUTE_LI,role,f"dupscan NEW (no copy in intake, no sealed/Mathlib match; no Li/Keiper statement in Theorems/Definitions/Vendor by grep); axioms {ax}")
# Cubic
for n,d in sdict('CubicDisc.lean').items():
    add('CubicDisc.lean',n,'COPY','plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean::RH.Plans.Hammer.JensenClosed.RH.Jensen.cubic_root_real_of_disc_nonneg',J_ROUTE_D3 if False else "NEW-door Jensen: rh_of_jensen_hyperbolic, rung d=3 (algebra)",'real cubic with disc ≥0 has only real roots',f"dupscan COPY_IN_OTHER_INTAKE (JensenClosed.lean; also Jensen/JHC); axioms {axs('CD',n)}")
GBR={'bG':'def: Gaussian moments ∫_{u>0} u^{2m}e^{-u²}','bG_eq':'bG m = Γ(m+½)/2','bG_succ':'bG(m+1)=(m+½) bG m','gauss_rung_three_exact':'Gaussian gives equality (both sides 0) in the d=3 shift-0 HOT inequality','gauss_turan_exact':'Gaussian gives equality in the d=2 Turán inequality (2n+1)b_n b_{n+2}=(2n+3)b_{n+1}²'}
for n,d in sdict('GaussBoundary.lean').items():
    sh=n.split('.')[-1]
    add('GaussBoundary.lean',n,'NEW','',"NEW-door Jensen: rh_of_jensen_hyperbolic rungs d=2,3 (boundary example; not an input)",GBR[sh],f"dupscan NEW; Mathlib exact? not applicable (Gaussian moment algebra); uses Mathlib integral_rpow_mul_exp_neg_mul_rpow and Gamma_add_one; axioms {axs('GB',n) if d['kind']=='theorem' else 'def'}")
PFR={'packet':'def: P(u)=(θ(u²)-1)/2','theta_flip':'θ(x)=x^{-1/2}θ(1/x) (Mathlib evenKernel functional equation)','packet_flip':'P(u)=P(1/u)/u+1/(2u)-1/2 (Riemann packet identity)','packet_pos':'P(u)>0'}
for n,d in sdict('PacketFlip.lean').items():
    sh=n.split('.')[-1]
    if sh=='theta_flip':
        add('PacketFlip.lean',n,'SPECIAL_CASE_OF','Mathlib HurwitzZeta.evenKernel_functional_equation + evenKernel_eq_cosKernel_of_zero','none',PFR[sh],f"proof in file is `rw [evenKernel_functional_equation, evenKernel_eq_cosKernel_of_zero]` (compiled); axioms {axs('PF',n)}")
    else:
        add('PacketFlip.lean',n,'NEW','','none (context: photon term of PhotonFree/photon_double doors; not wired)',PFR[sh],f"dupscan NEW; no packet/flip statement in Theorems (Hardy theta4_flip is a different statement); axioms {axs('PF',n) if d['kind']=='theorem' else 'def'}")
json.dump(rowsout,open('rows_small.json','w'))
print(len(rowsout),collections.Counter((r[0],r[2]) for r in rowsout))
