import re,subprocess,sys,os
R='/Users/tomblackburn/Developer/rh-lean'
W=R+'/work_spl_mi'
sys.path.insert(0,W)
import graph, fixsimpa
G=graph.G
order=open(W+'/'+sys.argv[1]).read().split()
only=sys.argv[2:]
status={}
if os.path.exists(W+'/status.txt'):
    for l in open(W+'/status.txt'):
        a=l.split(); status[a[0]]=a[1]
def comp(m):
    r=subprocess.run(['sh',W+'/compile.sh',m],capture_output=True,text=True,cwd=R)
    return r.stdout.strip()
for m in order:
    if only and m not in only: continue
    if status.get(m)=='ok' and not only: continue
    bad=[d for d in G[m] if status.get(d)!='ok']
    if bad:
        status[m]='skip'; print(m,'skip (dep',bad[0],')',flush=True); continue
    out=comp(m); print(out,flush=True)
    it=0
    while ' exit 0 ' not in out and it<6:
        it+=1
        k=fixsimpa.fix(m)
        if not k: break
        out=comp(m); print('  (after using! fixes:',k,')',out,flush=True)
    status[m]='ok' if ' exit 0 ' in out else 'fail'
    open(W+'/status.txt','w').write(''.join(f'{k} {v}\n' for k,v in status.items()))
