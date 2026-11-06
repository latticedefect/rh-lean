# for each node: the project declarations its statement needs (typeDeps, closed under type+value deps of non-theorems)
import json,os
REPO='/Users/tomblackburn/Developer/rh-lean'; W=os.path.dirname(os.path.abspath(__file__))+'/w'
C=json.load(open(REPO+'/scripts/pipeline/units/unit30.json'))
R={}
for c in C['modules']:
    p=f"{W}/run/{c['module']}/decl_graph.jsonl"
    for l in open(p):
        if l.strip(): r=json.loads(l); R[r['userName']]=r
def par(x):
    while x in R and R[x]['startLine']<=0 and '.' in x: x=x.rsplit('.',1)[0]
    return x if x in R and R[x]['startLine']>0 else None
need={}
for n in C['nodes']:
    s=n['src']; seen=set(); todo=[par(d) for d in R[s]['typeDeps']]
    while todo:
        d=todo.pop()
        if not d or d in seen: continue
        seen.add(d); r=R[d]
        todo+= [par(x) for x in r['typeDeps']]+([par(x) for x in r['valueDeps']] if r['kind']!='theorem' else [])
    for d in seen: need.setdefault(d,set()).add(s)
for d in sorted(need,key=lambda d:(R[d]['module'],R[d]['startLine'])):
    print(R[d]['module'].split('.')[-1],R[d]['kind'],'inst' if R[d]['isInstance'] else '',d,'<-',len(need[d]))
