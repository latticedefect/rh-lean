# modules part of the unit-30 config: lay-out of each intake file (spans omit the pasted duplicate chunks; one patch opens the owner namespaces)
import json,subprocess
REPO='/Users/tomblackburn/Developer/rh-lean'
SR='intake/raw/plans_2026-11-02'
D=json.load(open(REPO+'/work_unit30/dedup.json'))
# key, module, file, top namespace, what
M=[
('BK','BerryKeating','berrykeating/BerryKeating.lean','RH.Plans.BerryKeating','Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count'),
('OP','BKOperator','berrykeating/BKOperator.lean','RH.Plans.BerryKeating.Operator','a self-adjoint operator with the Berry-Keating property gives RH'),
('TH','BKTheta','berrykeating/BKTheta.lean','RH.Plans.BerryKeating.Theta','the periodized ground state in the critical strip via the theta kernel'),
('PL','BKPlancherel','berrykeating/BKPlancherel.lean','RH.Plans.BerryKeating.Plancherel','the throat spectral side by Mellin-Plancherel'),
('DE','BKDensity','berrykeating/BKDensity.lean','RH.Plans.BerryKeating.Density','the archimedean kernel against the Berry-Keating density'),
('BD','BKBoundary','berrykeating/BKBoundary.lean','RH.Plans.BerryKeating.Boundary','the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency'),
('MO','BKModular','berrykeating/BKModular.lean','RH.Plans.BerryKeating.Modular','the dilation as geodesic flow and the Fricke involution as S'),
('HE','BKHeisenberg','berrykeating/BKHeisenberg.lean','RH.Plans.BerryKeating.Heisenberg','the Heisenberg logarithmic uncertainty operator and the Tate multiplier'),
('LM','LaxMilgram','lax_milgram/LaxMilgram.lean','RH.Plans.LaxMilgram','Lax-Milgram on a real Hilbert space'),
('LP','LPMargin','lp_margin/LPMargin.lean','RH.Plans.LPMargin','the Lax-Phillips margin: a negative result'),
]
PRE={ # preamble modules, opened namespaces
'PL':(['Plans.Nov02.BerryKeating'],['RH.Plans.BerryKeating']),
'DE':(['Vendor.Nov02.ArchLogSharp'],['RH.Plans.DigammaFix.ArchLogSharp']),
'BD':(['Plans.Nov02.BerryKeating','Plans.Nov02.BKOperator'],['RH.Plans.BerryKeating','RH.Plans.BerryKeating.Operator']),
'MO':(['Plans.Nov02.BKBoundary','Plans.Nov02.BKTheta'],['RH.Plans.BerryKeating.Boundary','RH.Plans.BerryKeating.Theta']),
'HE':(['Plans.Nov02.BerryKeating','Plans.Nov02.BKPlancherel','Vendor.Nov02.ArchLogSharp'],['RH.Plans.BerryKeating','RH.Plans.BerryKeating.Plancherel','RH.Plans.DigammaFix.ArchLogSharp']),
}
def commit(f): return subprocess.check_output(['git','log','--format=%h','-1','--',SR+'/'+f],cwd=REPO,text=True).strip()
mods=[]
for k,name,f,ns,why in M:
    d=D.get(k,{})
    N=len(open(REPO+'/'+SR+'/'+f,encoding='utf-8').read().split('\n'))
    if open(REPO+'/'+SR+'/'+f,encoding='utf-8').read().endswith('\n'): N-=1
    c={'module':'Plans.Nov02.'+name,'file':f,'plan':SR+'/'+f,'plan_commit':commit(f),'section':'(whole file'+('' if not d else ' except the chunks of the pasted duplicates (config spans)')+'; commit '+commit(f)+', '+why+')','preamble':''}
    if d:
        cuts=sorted((s,e) for o,s,e in d.values())
        spans=[]; cur=1
        for s,e in cuts:
            if s>cur: spans.append([cur,s-1])
            cur=e+1
        if cur<=N: spans.append([cur,N])
        c['spans']=spans
        pm,ol=PRE[k]
        c['preamble']=''.join('import '+x+'\n' for x in pm)
        c['source_patches']=[{'name':'open_owners','old':'namespace '+ns+'\n','new':'namespace '+ns+'\nopen '+' '.join(ol)+'\n'}]
    mods.append(c)
json.dump(mods,open('modules.json','w'),indent=1,ensure_ascii=False)
for c in mods: print(c['module'],c['plan_commit'],c['preamble'].strip().replace('\n',' | '),len(c.get('spans',[])))
