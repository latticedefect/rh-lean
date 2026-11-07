import sys,re,json,collections
sys.path.insert(0,'.')
from load import *
exec(open('gen.py').read().split('# ---------- JENSEN CHAIN')[0])
rowsout=[]
ROUTE_B="RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent)"
ROUTE_P2M="RH.P2M.DeBruijnNewman.debruijn_newman_constant_nonneg (sealed Λ ≥ 0; not a door) / Polya door"
ROUTE_LI="NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES"
DWf='DeBruijnWired.lean';FDf='FillDeBruijn.lean'
DW=sdict(DWf);FD=sdict(FDf)
DWp='plans_2026-11-05/hammer/DeBruijnWired.lean::'
def fdrel(n): return n.replace('RH.Plans.Hammer.DeBruijnWired.','')
# part tables
FDsec=[(1,155,'preamble'),(156,371,'Part 1 polynomial case: cosine step shrinks the Im-strip'),(372,497,'Part 2 cosine operator on the Fourier side'),(498,652,'Part 2b cosh(a_k u)^(k+1) → e^{s u²}; H t ↦ H (t+s) limit'),(653,1613,'Part 3 Hadamard: Ξ as locally uniform limit of κ_n R_n (R_n real polys with zeros of Ξ)'),(1614,1853,'Part 4 assembly: polynomial case → H at t₀=0 (Hurwitz)'),(1854,2015,'Part 7 general t₀ reduced to HadamardStripApprox'),(2016,2094,'Part 8 statements: DeBruijnStrip/Contraction, t₀=0 unconditional'),(2095,9999,'Part 6 glue: zero-free half-plane ⇒ strip ⇒ real-rooted')]
DWsec=[(1,53,'preamble'),(54,153,'M13 Part 0 bridge to P2M DeBruijnNewman.H (thesis vs classical normalisation)'),(154,210,'M13 Part 1 StripAt, DeBruijnStrip/Contraction named Props, Newman monotonicity'),(211,296,'M13 Part 2 glue: zero-free half-plane ⇒ strip ⇒ real-rooted (conditional on DeBruijnStrip)'),(297,341,'M13 bootstrap along the flow (strip radius)'),(342,535,'M13 Part 3 where it ends: RealRooted 0 ↔ RH, Λ_T ≤ 0 ⇒ RH'),
 (536,747,'Part 1 polynomial case: cosine step shrinks the Im-strip'),(748,870,'Part 2 cosine operator on the Fourier side'),(871,1023,'Part 2b cosh(a_k u)^(k+1) → e^{s u²}; H t ↦ H (t+s) limit'),(1024,1981,'Part 3 Hadamard: Ξ as locally uniform limit of κ_n R_n (R_n real polys with zeros of Ξ)'),(1982,2221,'Part 4 assembly: polynomial case → H at t₀=0 (Hurwitz)'),(2222,2382,'Part 7 general t₀ reduced to HadamardStripApprox'),(2383,2460,'Part 8 statements: DeBruijnStrip/Contraction, t₀=0 unconditional'),(2461,2539,'Part 6 glue: zero-free half-plane ⇒ strip ⇒ real-rooted'),(2540,9999,'Wiring: FillDeBruijn proofs discharge FillM13 named hypotheses at t₀=0')]
def secof(tab,l):
    for a,b,n in tab:
        if a<=l<=b: return n
    return ''
SP_FD={ # short -> (verdict, match, evidence)
 'xi_zero_conj':('IN_DAG','RH.Thesis.Xi.xi_zero_conj (Theorems.Thm_RH_Thesis_Xi_xi_zero_conj)','dupscan IN_DAG, same statement'),
 'xi_one_sub':('IN_DAG','RH.Thesis.Reflection.xi_one_sub (Theorems.Thm_RH_Thesis_Reflection_xi_one_sub)','private, so not in dupscan; statement `xi (1 - s) = xi s` closed in Lean by `RH.Thesis.Reflection.xi_one_sub s`'),
 'xi_zero_one_sub':('SPECIAL_CASE_OF','RH.Thesis.Reflection.xi_one_sub','checked in Lean: rw [xi_one_sub]; exact h'),
 'xi_reflect':('SPECIAL_CASE_OF','RH.Thesis.Xi.xi_conj (Theorems.Thm_RH_Thesis_Xi_xi_conj)','checked in Lean: rw [xi_conj, conj_conj]'),
 'xiLine_differentiable':('SPECIAL_CASE_OF','RH.Thesis.Xi.xi_differentiable (Theorems.Thm_RH_Thesis_Xi_xi_differentiable)','checked in Lean: xi_differentiable.comp (fun_prop)'),
 'natDegree_comp_shift':('SPECIAL_CASE_OF','Mathlib Polynomial.natDegree_comp','checked in Lean: simp [natDegree_comp]'),
 'leadingCoeff_comp_shift':('SPECIAL_CASE_OF','Mathlib Polynomial.leadingCoeff_comp','checked in Lean: rw [leadingCoeff_comp (by simp)]; simp'),
 'eval_eq_prod':('SPECIAL_CASE_OF','Mathlib Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C + IsAlgClosed.card_roots_eq_natDegree','checked in Lean: 3-line proof from Mathlib'),
 'sq_norm_shift':('SPECIAL_CASE_OF','Mathlib Complex.sq_norm / Complex.normSq_apply','checked in Lean: rw [sq_norm, normSq_apply]; simp; ring'),
}
SP_FD["natDegree_comp_shift'"]=('SPECIAL_CASE_OF','Mathlib Polynomial.natDegree_comp','same one-liner as natDegree_comp_shift with X - C c (not separately compiled)')
SP_FD["leadingCoeff_comp_shift'"]=('SPECIAL_CASE_OF','Mathlib Polynomial.leadingCoeff_comp','same as leadingCoeff_comp_shift with X - C c (not separately compiled)')
def fdrole(sec_):
    return sec_
def fdroute(sec_,short_):
    if 'Part 0' in sec_: return ROUTE_P2M
    return ROUTE_B
ROLE_FD={
 'deBruijnStrip_at_zero':'UNCONDITIONAL de Bruijn at t₀=0: StripAt 0 δ ⇒ RealRooted t for t ≥ δ²/2',
 'deBruijnContraction_at_zero':'UNCONDITIONAL strip contraction at t₀=0: δ ↦ √(δ²-2t)',
 'realRooted_of_zero_free':'zero-free Re s>θ ⇒ RealRooted t for t ≥ (θ-½)²/2 (unconditional)',
 'realRooted_of_eighth':'UNCONDITIONAL: H t real-rooted for all t ≥ 1/8 (Λ_thesis ≤ 1/8, i.e. de Bruijn Λ ≤ 1/2)',
 'realRooted_of_sevenEighths':'ζ≠0 on Re s>7/8 ⇒ RealRooted t for t ≥ 9/128',
 'stripAt_of_zero_free':'strip contraction along the flow from a zero-free half-plane',
 'deBruijnStrip_of_ge_eighth':'real-rooted from t₀ ≥ 1/8 propagates (strip form)',
 'poly_strip':'polynomial case of de Bruijn: real poly with roots in |Im|≤b ⇒ N cosine steps give Im² ≤ max(b²-N a²,0)',
 'cosStep_eval_ne_zero':'one cosine step moves the Im-strip: no zeros with Im² > b²-a²',
 'tendstoLocallyUniformly_cosOp_H':'(cos(a_k D))^{k+1} H t → H(t+s) locally uniformly (Trotter step)',
 'hadamard_B_real':'Hadamard factor exponent B is real for ξ',
 'G_tendsto':'partial Hadamard products converge locally uniformly to Ξ on the line',
 'κP_tendsto':'κ_n R_n → Ξ locally uniformly with R_n real polynomials',
 'contraction_gen':'general contraction for a StripAt/StripApprox hypothesis at t₀',
 'deBruijnStrip_of_hadamard':'DeBruijnStrip for general t₀ from HadamardStripApprox (OPEN named Prop, no theorem)',
 'deBruijnContraction_of_hadamard':'DeBruijnContraction for general t₀ from HadamardStripApprox',
 'H_zero_eq_zero_iff':'zeros of H 0 are the nontrivial zeros 1/2+iz of ζ',
 'near_line_of_zero_free':'zero-free Re s>θ ⇒ nontrivial zeros within θ-½ of the critical line',
 'stripAt_zero_of_zero_free':'zero-free Re s>θ ⇒ StripAt 0 (θ-½)',
}
def fdinfo(f,n,d):
    r=fdrel(n)
    sh=r.split('.')[-1]
    isM13='.FillM13.' in ('.'+n.replace('RH.Plans.Hammer.DeBruijnWired','')) or r.startswith('RH.Plans.FillM13.')
    return r,sh,isM13
def dwemit(f,names,D,tag):
    for n in names:
        if re.search(r'\.eq_\d+$|\.eq_def$|\.mk\.|congr_simp|_proof_\d+$|\._simp_',n): continue
        d=D.get(n)
        line=d['line'] if d else 0
        kind=d['kind'] if d else 'theorem'
        if f==DWf:
            sec_=secof(DWsec,line)
        else: sec_=secof(FDsec,line)
        r=n.replace('RH.Plans.Hammer.DeBruijnWired.','')
        isM13=r.startswith('RH.Plans.FillM13.')
        sh=r.split('.')[-1]
        role=ROLE_FD.get(sh) or sec_
        if isM13 and sh in ROLE_FD: role=ROLE_FD[sh]
        if kind in('def','abbrev','structure','instance','class'): role='def: '+role
        ax=axs(tag,n) if kind in('theorem','lemma') else 'def'
        route=fdroute(sec_,sh)
        rl=r
        isWire = f==DWf and line>=2540
        # M13 specific roles
        M13R={'realRooted_zero_iff_rh':'RealRooted 0 ↔ RiemannHypothesis (⇒ is sealed door at t=0; ⇐ new)',
              'rh_of_lambdaT_le_zero':'DOOR: (∃ s, RealRooted s) → Λ_T ≤ 0 → RiemannHypothesis',
              'lambdaT_eq_zero_of_rh':'RH → Λ_T = 0 (with Λ ≥ 0)','chain_ends_at_rh':'zero-free θ ⇒ 0≤Λ_T≤(θ-½)²/2, bound=0 iff θ=½, Λ_T≤0 ⇒ RH',
              'lambdaT_le_eighth':'Λ_T ≤ 1/8 given DeBruijnStrip (named Prop)','realRooted_mono':'Newman monotonicity: RealRooted t₀ ⇒ RealRooted t for t ≥ t₀ (given DeBruijnStrip)',
              'realRooted_ray':'RealRooted on the ray (Λ_T,∞) (given DeBruijnStrip)','nonneg_of_realRooted':'RealRooted t ⇒ t ≥ 0 (from sealed P2M Λ≥0)',
              'lambdaT_nonneg':'Λ_T ≥ 0 (from sealed P2M debruijn_newman_constant_nonneg)','phi_two_mul':'Φ_thesis(2v)=Φ_CNV(v)','H_eq_two_mul_cnv':'H t z = 2·H_CNV(4t,2z)',
              'realRooted_iff_hasOnlyRealZeros':'RealRooted t ↔ P2M HasOnlyRealZeros (4t)','lambdaT_eq':'Λ_T = Λ_CNV/4',
              'deBruijnTransfer_filled':'WIRING: DeBruijnStrip hypothesis discharged at t₀=0: StripAt 0 δ ⇒ RealRooted t for t ≥ δ²/2',
              'lambdaT_le_of_zero_free_filled':'WIRING: Λ_T ≤ (θ-½)²/2 from zero-free Re s>θ, unconditional','lambdaT_le_eighth_filled':'WIRING: Λ_T ≤ 1/8 unconditional',
              'lambdaT_le_of_sevenEighths_filled':'WIRING: Λ_T ≤ 9/128 given ζ≠0 on Re s>7/8','lambdaT_squeeze':'WIRING: 0 ≤ Λ_T ≤ (θ-½)²/2 given ζ≠0 on Re s>θ'}
        if isM13 and sh in M13R: role=M13R[sh]
        if isWire and sh in M13R: role=M13R[sh]
        if isWire: route=ROUTE_B
        if f==DWf and isM13:
            # M13 versions; in FillM13.lean (B1)
            if sh in ('rh_of_lambdaT_le_zero','lambdaT_eq_zero_of_rh','realRooted_zero_iff_rh'): route=ROUTE_B+"; also an RH-concluding/↔ statement not in ROUTES"
        # verdict
        spec=SP_FD.get(sh) if (not isM13) else None
        if f==DWf:
            if isWire:
                add(f,n,'CANONICAL' if False else 'NEW','',route,role,f"only in DeBruijnWired.lean (wiring of FD proofs into FillM13 statements); dupscan NEW; axioms {ax}")
                continue
            if spec:
                add(f,n,spec[0],spec[1],route,role,f"{spec[2]}; axioms {ax}; canonical body also for copies in FillDeBruijn.lean")
                continue
            if isM13:
                m13file='plans_2026-11-03/fill/FillM13.lean::'+r
                add(f,n,'CANONICAL','',route,role,f"CANONICAL (DeBruijnWired.lean ⊃ FillM13.lean: all 37 FillM13 decls statement- and body-identical here, dupscan COPY_IN_OTHER_INTAKE with {m13file.split('::')[0]} (B1)); named-Prop (DeBruijnStrip) version; axioms {ax}")
            else:
                add(f,n,'CANONICAL','',route,role,f"CANONICAL (DeBruijnWired.lean ⊃ FillDeBruijn.lean: all 168 FillDeBruijn decls statement- and body-identical, dupscan COPY_IN_OTHER_INTAKE with FillDeBruijn.lean); axioms {ax}")
        else:
            # FD
            r2=r.replace('RH.Plans.FillDeBruijn.','')
            dwn=DWp+'RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.'+r2
            sc=dscan(f,n)
            scs=f"dupscan {sc[2]}" if sc else 'private/not scanned by dupscan; text comparison'
            if spec:
                add(f,n,spec[0],spec[1],route,role,f"{spec[2]}; {scs}; canonical copy DeBruijnWired.lean::...FillDeBruijn.{r2}; axioms {ax}")
            else:
                add(f,n,'COPY',dwn,route,role,f"{scs}; statement and proof text-identical to DeBruijnWired.lean copy (DeBruijnWired ⊃ FillDeBruijn); axioms {ax}")
dwemit(DWf,list(DW.keys())+[k[1] for k in rows if k[0]==F[DWf] and k[1] not in DW],DW,'DW')
dwemit(FDf,list(FD.keys())+[k[1] for k in rows if k[0]==F[FDf] and k[1] not in FD],FD,'FD')
json.dump(rowsout,open('rows_fd.json','w'))
print(len(rowsout),collections.Counter((r[0],r[2]) for r in rowsout))
