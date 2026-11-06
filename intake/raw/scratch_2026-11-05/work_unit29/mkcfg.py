import json,sys,subprocess
sys.path.insert(0,'/Users/tomblackburn/Developer/rh-lean/work_unit29')
from nodelist import NODES
REPO='/Users/tomblackburn/Developer/rh-lean'
SR='intake/raw/plans_2026-11-02'
mods=json.load(open(REPO+'/work_unit29/modules.json'))
REN={'RH.Plans.'+x:'RH.'+x for x in 'WeilCS E8Hodge HodgeRealisation NaturalHodge E8Absorption DLadder CascadeBridge Hum167'.split()}
cfg={'unit':'unit29','source_kind':'plan','source_root':SR,
'why':'Tom 2026-11-02 ("okay but there is so much more stuff"; relayed): unit 29 seals the rest of plans_2026-11-02 in one pass by the vendored path of units 18-28 (no blind read-back): ten whole intake files. weil_cs/CastelnuovoSeveri.lean @f01645e2 (Castelnuovo-Severi and the Weil bound from the Hodge hypothesis alone; the one owner of HodgeHyp), e8_hodge/E8Hodge.lean @c26d2a88 (the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots), HodgeRealisation.lean @640650dc (the Hodge realisation, its converse, the rank obstruction), NaturalHodge.lean @8931fbe1 (the natural realisation and the level-167 finite model), E8Absorption.lean @8931fbe1 (the E8 absorption spectrum; owner of the weight-generic theta/Mellin machinery), DLadder.lean @eb441684 (Theta_E8 = E4, Z_E8 = 240 2^-s zeta(s) zeta(s-3), the E8 lines), DLadderLow.lean @c1198115 (D = 2), DLadderFour.lean @bd7a14c3 (Jacobi four squares, D = 4), CascadeBridge.lean @ba066e64 (Tom\'s cascade bridge and the D = 16 rung), hum167/Hum167.lean @33a9031b (167 and the cubic/sextic cancellation). Pasted duplicates are left out and the module imports the owner (config spans + one patch opening the owner namespaces, unit 28\'s device): HodgeHyp (owner CastelnuovoSeveri) from E8Hodge, HodgeRealisation, NaturalHodge, CascadeBridge; the E8Absorption block from DLadder, DLadderLow, DLadderFour and CascadeBridge; the L167 level-167 model of NaturalHodge and the DLadder theta block from CascadeBridge. Copies that differ (the weight-generic ThetaData/thetaFE/Mellin machinery of DLadderLow, DLadderFour and CascadeBridge\'s D16Rung, NaturalHodge\'s HodgeRealisation extending HodgeCore) are kept separate in their own namespaces. The namespaces RH.Plans.X become RH.X (namespace_renames). The frozen weilForm, IsWindow, poleMoment, combo, the sealed hub and Brandt/level-167 data are reused through the sealed statements and frozen Definitions, never redefined; new definitions needed by node statements go into new Def_ bundles.',
'source_env':'Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the pin) with rh-lean\'s built modules (Definitions, Theorems, Vendor) on the path; the laid-out modules compile as they are',
'scoped_context':True,'modules':mods,'namespace_renames':REN,'external_bundles':{},'open_statements':{},'extra_imports':{},'mathlib_renames':{},'proof_patches':{},'nodes':[]}
BWHY={
'WeilCS':'the Hodge hypothesis HodgeHyp B H (no class orthogonal to H has positive square), the ONE copy: E8Hodge, HodgeRealisation, NaturalHodge and CascadeBridge each pasted it and now import this one',
'E8Hodge':'the rank-10 lattice U + E8(-1) of the E8 Hodge model: the real Cartan matrix C8, negForm, perp, the index type Idx = Fin 2 + Fin 8, the matrices U2 and A0 (the Weil-side matrix with one negative direction), latB = negForm A0, the class Hcls = e + f, the embedding iota8 of the E8 summand and the trivial lattice Tu',
'HodgeRealisation':'the Hodge realisation structure (a space N x with form B x, class H x, linear map U x, the Hodge hypothesis and the Weil equation on photon-orthogonal windows; with its two field instances) and the polarised Weil Gram matrix weilGram',
'NaturalHodge':'the natural Hodge realisation: the log-chart Fricke and Hecke maps on windows, HodgeCore, NatData (Fricke F, Hecke T, scaling maps), the HodgeRealisation extending HodgeCore of this file, NaturalHodgeRealisation, EvenNaturalRealisation, the odd half (oddTests, OddLinearRealisation, OddPolarisation) and the level-167 finite model (the 15 x 15 matrices, BH, F167, T167, FiniteNaturalModel, finite167) with the helper theorems the finite model uses',
'E8Absorption':'the weight-generic theta/Mellin machinery and its E8 instance: the half-sum, the E8 and Z^8 theta series, ThetaData, thetaFE, the Epstein and periodised series, Z_E8, the absorption state P8, its regularisation P8reg and the completed function Lambda8, with the helper theorems the definitions use',
'DLadder':'the modular side of Theta_E8 = E4 and the E8 zeta continuation: Qi, ThetaE8c, ThetaH, thetaE8MF, the coefficients rE8, Qh, ZE8cont, Zfun, with the helper theorems the definitions use',
'DLadderLow':'the D = 2 rung: its own ThetaData, thetaFE, N2, Z2Nz, Q2, Z2FE, ZZ2, P2reg, Lambda2 and the character chiC of conductor 4, with the helper theorems the definitions use',
'DLadderFour':'the D = 4 rung: the Hurwitz order (hq, Hur, the type of Hurwitz quaternions, left Euclidean division), the shell S n of norm n, the Z^4 theta series, its own ThetaData, thetaFE, ZZ4, P4reg, Lambda4, with the helper theorems the definitions use',
'CascadeBridge':'Tom\'s cascade bridge: the sigma-away functions (sigma_1 with the factor at q removed), CascadeLevel (a finite place: space, form, photon, Fricke, Hecke), the level-167 instance level167, CascadeBridge (a directed tower of levels with windows mapped in) and the D = 16 rung (Pair, rPair, thetaPairMF, ZPair, P16reg and its theta machinery)'}
import os
R_={}
for c in mods:
    for l in open(REPO+'/work_unit29/w/run/'+c['module']+'/decl_graph.jsonl'):
        if l.strip(): r=json.loads(l); R_[r['userName']]=r
byM={}
for name in json.load(open(REPO+'/work_unit29/closure2.json')):
    mod=R_[name]['module'].split('.')[-1]; byM.setdefault(mod,[]).append(name)
MODN={'WeilCS':'CastelnuovoSeveri'}
ORD=[m['module'].split('.')[-1] for m in mods]
for k,names in sorted(byM.items(),key=lambda kv:ORD.index(kv[0])):
    short={'CastelnuovoSeveri':'WeilCS'}.get(k,k)
    cfg['external_bundles']['Def_RH_'+short]={'decls':[['Plans.Nov02.'+k,n] for n in names],'why':BWHY[short]+' (the source file '+[m for m in mods if m['module']=='Plans.Nov02.'+k][0]['file']+'); main freezes no such object to reuse; frozen with this unit'}
for m,ns,names in NODES:
    for x in names.split(): cfg['nodes'].append({'module':'Plans.Nov02.'+m,'src':ns+x,'rh':ns+x})
# rh = renamed source name
for n in cfg['nodes']:
    r=n['rh']
    for o,nn in REN.items():
        if r==o or r.startswith(o+'.'): r=nn+r[len(o):]; break
    n['rh']=r
json.dump(cfg,open(REPO+'/scripts/pipeline/units/unit29.json','w'),indent=1,ensure_ascii=False)
print(len(cfg['nodes']),{k:len(v['decls']) for k,v in cfg['external_bundles'].items()})
