# full closure: node statements' type deps, then for every absorbed declaration its type deps AND value deps (theorems included)
import json,os,sys,collections
REPO='/Users/tomblackburn/Developer/rh-lean'; W=os.path.dirname(os.path.abspath(__file__))+'/w'
C=json.load(open(REPO+'/scripts/pipeline/units/unit29.json'))
R={}
for c in C['modules']:
    for l in open(f"{W}/run/{c['module']}/decl_graph.jsonl"):
        if l.strip(): r=json.loads(l); R[r['userName']]=r
def par(x):
    while x in R and R[x]['startLine']<=0 and '.' in x: x=x.rsplit('.',1)[0]
    return x if x in R and R[x]['startLine']>0 else None
NODES={n['src'] for n in C['nodes']}
def closure(s):
    seen=set(); todo=[par(d) for d in R[s]['typeDeps']]
    while todo:
        d=todo.pop()
        if not d or d in seen: continue
        seen.add(d); r=R[d]
        todo+=[par(x) for x in r['typeDeps']]+[par(x) for x in r['valueDeps']]
    return seen
if __name__=='__main__':
    per={n['src']:closure(n['src']) for n in C['nodes']}
    allc=set().union(*per.values())
    print('total absorbed',len(allc))
    bym=collections.Counter(R[d]['module'].split('.')[-1] for d in allc); print(dict(bym))
    ov=sorted(allc&NODES); print('nodes inside closure:',ov)
    sz=sorted(((len(v),k) for k,v in per.items()),reverse=True)[:25]; print(sz)
    json.dump(sorted(allc,key=lambda d:(R[d]['module'],R[d]['startLine'])),open('closure2.json','w'))
