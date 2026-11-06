import re,subprocess,sys,os
R='/Users/tomblackburn/Developer/rh-lean'
W=R+'/work_spl'; SRC=R+'/intake/raw/plans_2026-11-02/sphere_packing/port'
order=open(W+'/order.txt').read().split()
status={}
if os.path.exists(W+'/status.txt'):
    for l in open(W+'/status.txt'):
        a=l.split(); status[a[0]]=a[1]
only=sys.argv[1:]
def deps(m):
    p=SRC+'/'+m.replace('.','/')+'.lean'
    return [x for l in open(p) for x in re.findall(r'^(?:public |meta )*import (?:all )?(SpherePacking\S*)',l)]
for m in order:
    if only and m not in only: continue
    if status.get(m)=='ok' and not only: continue
    bad=[d for d in deps(m) if status.get(d)!='ok']
    if bad:
        status[m]='skip'; print(m,'skip (dep',bad[0],')',flush=True); continue
    r=subprocess.run(['sh',W+'/compile.sh',m],capture_output=True,text=True,cwd=R)
    out=r.stdout.strip()
    print(out,flush=True)
    status[m]='ok' if ' exit 0 ' in out else 'fail'
    open(W+'/status.txt','w').write(''.join(f'{k} {v}\n' for k,v in status.items()))
