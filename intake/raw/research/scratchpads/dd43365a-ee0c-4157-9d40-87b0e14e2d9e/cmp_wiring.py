import sys,re
def parse(p):
    lines=open(p).read().split('\n')
    sec=None; entries={}; order=[]; cur=None; closed=[]; provs={}; provorder=[]
    for l in lines:
        if l.startswith('### CLOSED'): sec='closed'; continue
        if l.startswith('### ALL TARGETS'): sec='all'; continue
        if l.startswith('### PROVIDERS'): sec='prov'; continue
        if sec=='closed' and l.strip(): closed.append(l.strip())
        elif sec in ('all','prov'):
            if l.startswith('== '):
                cur=(sec,l); (entries if sec=='all' else provs)[l]=[]; (order if sec=='all' else provorder).append(l)
            elif l.strip(): (entries if sec=='all' else provs)[cur[1]].append(l)
    return closed,entries,order,provs,provorder
a=parse(sys.argv[1]); b=parse(sys.argv[2])
print("closed baseline:",a[0]); print("closed new (OAI):",[c for c in b[0] if not c.startswith('RHProof')])
oa=a[2]; ob=[k for k in b[2] if k in a[1]]
print("bridge target order same:", oa==ob, len(oa), len(ob))
chg=0; ax=0
for k in oa:
    body=[l for l in b[1][k] if '[AXIOM' not in l]
    if body!=a[1][k]: chg+=1; print("CHANGED",k)
    axl=[l for l in b[1][k] if '[AXIOM' in l]
    if axl: ax+=1; print("AXIOMS on",k,[l.strip() for l in axl])
print("changed bridge entries:",chg,"bridge entries with axioms:",ax)
pa=a[4]; pb=[k for k in b[4] if k in a[3]]
print("provider heads same order:", pa==pb)
for k in pa:
    x=a[3][k]; y=b[3].get(k)
    if y is None: print("MISSING head",k); continue
    if x!=y:
        if sorted(x)==sorted(y): print("provider ORDER differs",k)
        else: print("provider CHANGED",k); print(" old",x); print(" new",y)
print("new targets:", [k for k in b[2] if k not in a[1]])
print("new heads:", [k for k in b[4] if k not in a[3]])
