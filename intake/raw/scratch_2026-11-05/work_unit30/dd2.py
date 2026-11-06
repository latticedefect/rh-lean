# dedup analysis v2: ordered owners, normalisation, forced keeps (node theorems), closure rule (ii); writes dedup.json
import re,sys,json,collections
sys.path.insert(0,'/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad'); sys.path.insert(0,'.')
import chunks as C
from nodelist import NODES
FILES=dict(C.FILES); FILES['ALS']='digamma_fix/ArchLogSharp.lean'
ORDER=['BK','OP','TH','PL','ALS','DE','BD','MO','HE','LM','LP']
MODNAME={'BK':'BerryKeating','OP':'BKOperator','TH':'BKTheta','PL':'BKPlancherel','DE':'BKDensity','BD':'BKBoundary','MO':'BKModular','HE':'BKHeisenberg','LM':'LaxMilgram','LP':'LPMargin'}
NODESHORT={'BerryKeating':set(),}
NS={m:set(n.split()) for m,_,n in NODES}
def norm(t):
    t=C.strip(t)
    for q in ['RH.Thesis.Throat.','HurwitzZeta.','RH.Thesis.']: t=t.replace(q,'')
    t=re.sub(r'\blemma\b','theorem',t)
    return t
CH={}
for k in ORDER:
    L,ch=C.chunks(FILES[k])
    CH[k]=[(s,e,kind,name,norm('\n'.join(L[s-1:e]))) for s,e,kind,name in ch]
FORCE_SAME={('BD','eigenvalue_real_of_isSelfAdjoint'):'OP'}
def toks(t): return set(x.split('.')[-1] for x in re.findall(r"[A-Za-z_][\w'ℝ.]*",t))
res={}
omit_by={}   # module -> {name: owner}
for later in ORDER:
    if later=='ALS': continue
    mine={name:(s,e,kind,n) for s,e,kind,name,n in CH[later]}
    keep=NS.get(MODNAME.get(later,''),set())
    same={}
    for name,(s,e,kind,n) in mine.items():
        if name in keep: continue
        if (later,name) in FORCE_SAME: same[name]=FORCE_SAME[(later,name)]; continue
        for o in ORDER[:ORDER.index(later)]:
            if o in MODNAME and omit_by.get(o,{}).get(name): continue  # owner's own copy omitted: the true owner is earlier
            for s2,e2,k2,n2,nn in CH[o]:
                if n2==name and nn==n: same[name]=o; break
            if name in same: break
    ch=True
    while ch:
        ch=False
        for name in list(same):
            if (later,name) in FORCE_SAME: continue
            T=toks(mine[name][3])
            bad=[m for m in mine if m!=name and m in T and m not in same]
            if bad: print('  drop',later,name,'mentions',bad); del same[name]; ch=True
    omit_by[later]=same
    print(later,len(same),sorted(same.items()))
json.dump({m:{n:[o,CH[m][[x[3] for x in CH[m]].index(n)][0],CH[m][[x[3] for x in CH[m]].index(n)][1]] for n,o in s.items()} for m,s in omit_by.items()},open('dedup.json','w'),indent=1)
