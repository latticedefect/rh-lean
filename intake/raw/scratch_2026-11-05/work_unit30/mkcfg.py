import json,sys,subprocess
sys.path.insert(0,'/Users/tomblackburn/Developer/rh-lean/work_unit30')
from nodelist import NODES
REPO='/Users/tomblackburn/Developer/rh-lean'
SR='intake/raw/plans_2026-11-02'
mods=json.load(open(REPO+'/work_unit30/modules.json'))
REN={'RH.Plans.BerryKeating':'RH.BerryKeating','RH.Plans.LaxMilgram':'RH.LaxMilgram','RH.Plans.LPMargin':'RH.LPMargin'}
cfg={'unit':'unit30','source_kind':'plan','source_root':SR,
'why':'Tom 2026-11-02 ("okay but there is so much more stuff"; relayed): unit 30 seals the Berry-Keating files, Lax-Milgram and the Lax-Phillips margin in one pass by the vendored path of units 18-29 (no blind read-back): ten whole intake files, all committed on main and sorry-free. berrykeating/BerryKeating.lean @a5dbafdd (the generator A f = u f\' + f/2 of the throat flow, its Mellin diagonalisation, the Mellin spectrum of the ground state, the semiclassical count), BKOperator.lean @24718412 (a self-adjoint operator with the Berry-Keating property gives RH), BKTheta.lean @72a9cb8d (the zeros in the strip as the vanishing of the Mellin spectrum of the regularised periodized ground state), BKPlancherel.lean @ae5c0c8c (the throat spectral side: Mellin-Plancherel, 1/sqrt cosh <-> |Gamma_R|^2), BKDensity.lean @0226a145 (the archimedean kernel against the Berry-Keating density log(E/2 pi)/2 pi), BKBoundary.lean @989381c4 (Fricke, Dirichlet and Neumann at u = 1, the half-line deficiency (1,0)), BKModular.lean @4f5dc882 (the dilation as geodesic flow on the upper half-plane and the Fricke involution as S), BKHeisenberg.lean @59d54587 (the Heisenberg logarithmic uncertainty operator against the Tate multiplier and the archimedean kernel), lax_milgram/LaxMilgram.lean @8931fbe1 (Lax-Milgram on a real Hilbert space), lp_margin/LPMargin.lean @4cba156e (the Lax-Phillips margin: a negative result). Pasted duplicates are left out and the module imports the owner (config spans + one patch opening the owner namespaces, units 28 and 29\'s device): mellin_gaussian, mellin_xi (owner BerryKeating) from BKPlancherel; bk (BerryKeating) and eigenvalue_real_of_isSelfAdjoint (BKOperator) from BKBoundary; the fricke/logChart/IsEven/IsOdd block (BKBoundary) and periodized, hasSum_xi_periodized, poleTerm, periodizedReg (BKTheta) from BKModular; the Plancherel block of 28 declarations (BKPlancherel) and mellin_dilate (BerryKeating) from BKHeisenberg; and, across units, the 11 helper lemmas of the Stirling comparison that BKDensity and BKHeisenberg copied from digamma_fix/ArchLogSharp.lean (unit 27: midpoint_bound, tailB, partial_sum_bound, hasSum_re_digamma, ...) are left out and their owner is unit 27\'s sealed Vendor.Nov02.ArchLogSharp. Copies that differ are kept separate in their own namespaces. The namespaces RH.Plans.BerryKeating, RH.Plans.LaxMilgram, RH.Plans.LPMargin become RH.BerryKeating, RH.LaxMilgram, RH.LPMargin (namespace_renames). The frozen archKernel, weilForm, xi, dilate and the sealed digamma series are reused through the sealed statements and frozen Definitions, never redefined; new definitions needed by node statements go into new Def_ bundles.',
'source_env':'Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the pin) with rh-lean\'s built modules (Definitions, Theorems, Vendor) on the path; the laid-out modules compile as they are',
'scoped_context':True,'modules':mods,'namespace_renames':REN,'external_bundles':{},'open_statements':{},'extra_imports':{},'mathlib_renames':{},'proof_patches':{},'nodes':[]}
BNAME={'BerryKeating':'Def_RH_BerryKeating','BKTheta':'Def_RH_BerryKeating_Theta','BKPlancherel':'Def_RH_BerryKeating_Plancherel','BKDensity':'Def_RH_BerryKeating_Density','BKBoundary':'Def_RH_BerryKeating_Boundary','BKModular':'Def_RH_BerryKeating_Modular','BKHeisenberg':'Def_RH_BerryKeating_Heisenberg','LPMargin':'Def_RH_LPMargin'}
BWHY={
'BerryKeating':'the Berry-Keating generator bk f u = u f\'(u) + f(u)/2 (H = -iA = (xp + px)/2), the ONE copy: BKBoundary pasted it and now imports this one',
'BKTheta':'the periodized ground state P(u) = sum_{n >= 1} xi(n u), its pole term 2^{1/4}/(2u), the regularised state P - pole and the theta remainder thetaReg, the ONE copy: BKModular pasted the first three',
'BKPlancherel':'the log-variable ground state psi(u) = e^{-u/2} xi(e^{-u}) and the Mellin spectrum specM(t) = Mellin xi (1/2 + it) on the critical line, the ONE copy: BKHeisenberg pasted both',
'BKDensity':'the Berry-Keating state count bkCount(E) = (E/2 pi)(log(E/2 pi) - 1) + 1 (the tail tailB of the Stirling comparison is unit 27\'s frozen Def_RH_Plans_DigammaFix_ArchLogSharp, reused)',
'BKBoundary':'the Fricke reflection fricke, the sectors IsEven and IsOdd, the log chart, and the half-line / full-line operator T = -i d/dv on L2 (test functions testFns, dTest, toL2, the domain Top, expC, Thalf, Tfull, psiPlus) with the helper theorems the definitions use',
'BKModular':'the upper half-plane side: the imaginary-axis point iy and axisPt, the diagonal matrix diagMat, the reflection Sr, the reflection reflect(z) = -conj z and the axis coordinate axisCoord',
'BKHeisenberg':'the Tate multiplier tate(s) = Gamma_R(s)/Gamma_R(1-s), the dilated Gaussians gaussC, the logarithmic moment lnMoment, the Fourier modulus fhat, the Heisenberg functional heis and the spectral quadratic form specQuad',
'LPMargin':'the Lax-Phillips margin: the pair kernel kpair and form bpair, the energy, the margin, the log-derivative phi of the completed Gamma factor and the odd arithmetic part archOdd'}
R_={}
for c in mods:
    for l in open(REPO+'/work_unit30/w/run/'+c['module']+'/decl_graph.jsonl'):
        if l.strip(): r=json.loads(l); R_[r['userName']]=r
byM={}
for name in json.load(open(REPO+'/work_unit30/closure2.json')):
    mod=R_[name]['module'].split('.')[-1]; byM.setdefault(mod,[]).append(name)
ORD=[m['module'].split('.')[-1] for m in mods]
for k,names in sorted(byM.items(),key=lambda kv:ORD.index(kv[0])):
    cfg['external_bundles'][BNAME[k]]={'decls':[['Plans.Nov02.'+k,n] for n in names],'why':BWHY[k]+' (the source file '+[m for m in mods if m['module']=='Plans.Nov02.'+k][0]['file']+'); main freezes no such object to reuse; frozen with this unit'}
for m,ns,names in NODES:
    for x in names.split(): cfg['nodes'].append({'module':'Plans.Nov02.'+m,'src':ns+x,'rh':ns+x})
for n in cfg['nodes']:
    r=n['rh']
    for o,nn in REN.items():
        if r==o or r.startswith(o+'.'): r=nn+r[len(o):]; break
    n['rh']=r
json.dump(cfg,open(REPO+'/scripts/pipeline/units/unit30.json','w'),indent=1,ensure_ascii=False)
print(len(cfg['nodes']),{k:len(v['decls']) for k,v in cfg['external_bundles'].items()})
