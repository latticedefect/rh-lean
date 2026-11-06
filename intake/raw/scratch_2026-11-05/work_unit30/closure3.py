# full closure with Stage 1 deps AND Stage 2 syntactic references (rfl-simp lemmas, instance-less text uses)
import json,os,sys,collections,bisect
REPO='/Users/tomblackburn/Developer/rh-lean'; W=os.path.dirname(os.path.abspath(__file__))+'/w'
C=json.load(open(REPO+'/scripts/pipeline/units/unit30.json'))
R={}; FACT={}; REF={}
for c in C['modules']:
    m=c['module']
    for l in open(f"{W}/run/{m}/decl_graph.jsonl"):
        if l.strip(): r=json.loads(l); R[r['userName']]=r
    fs=[json.loads(l) for l in open(f"{W}/run/{m}/sketch_info.jsonl") if l.strip()]
    FACT[m]=sorted([f for f in fs if f['kind']=='decl'],key=lambda f:f['declStart']['offset'])
    REF[m]=sorted([f for f in fs if f['kind']=='ref'],key=lambda f:f['start']['offset'])
def par(x):
    while x in R and R[x]['startLine']<=0 and '.' in x: x=x.rsplit('.',1)[0]
    return x if x in R and R[x]['startLine']>0 else None
def fact(d):
    r=R[d]; m=r['module']
    g=[f for f in FACT[m] if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
    assert len(g)==1,(d,len(g)); return g[0]
def refs(d,statement_only=False):
    r=R[d]; m=r['module']; f=fact(d); a=f['declStart']['offset']; z=(f['valStart']['offset'] if statement_only and f['valStart'] else f['declEnd']['offset'])
    out=set()
    for x in REF[m]:
        if x['start']['offset']>=a and x['end']['offset']<=z:
            p=par(x['const'])
            if p and p!=d: out.add(p)
    return out
NODES={n['src'] for n in C['nodes']}
def closure(s):
    seen=set(); todo=[par(d) for d in R[s]['typeDeps']]+list(refs(s,True))
    while todo:
        d=todo.pop()
        if not d or d in seen: continue
        seen.add(d); r=R[d]
        todo+=[par(x) for x in r['typeDeps']+r['valueDeps']]+list(refs(d))
    return seen
if __name__=='__main__':
    per={n['src']:closure(n['src']) for n in C['nodes']}
    allc=set().union(*per.values())
    print('total absorbed',len(allc))
    print(dict(collections.Counter(R[d]['module'].split('.')[-1] for d in allc)))
    print('nodes inside closure:',sorted(allc&NODES))
    json.dump(sorted(allc,key=lambda d:(R[d]['module'],R[d]['startLine'])),open('closure2.json','w'))
