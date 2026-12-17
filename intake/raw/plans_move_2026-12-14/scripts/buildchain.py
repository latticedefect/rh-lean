import os, sys, subprocess, time
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
from closure import imports, path, B
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
STD=('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq','Plausible','ProofWidgets','LeanSearchClient','ImportGraph','Architect','LeanArchitect','Checkdecls')
def isbuilt(m): return os.path.exists(B+m.replace('.','/')+'.olean')
def unbuilt_graph(targets):
    g={}; st=list(targets)
    while st:
        m=st.pop()
        if m in g or m.split('.')[0] in STD or isbuilt(m): continue
        if not os.path.exists(path(m)): raise SystemExit('missing '+m)
        deps=[d for d in imports(path(m)) if d.split('.')[0] not in STD]
        g[m]=deps; st+=deps
    return g
def nlean():
    out=subprocess.run("ps -axo args= | grep -E '^[^ ]*/bin/lean ' | grep -v -- '--server' | grep -v -- '--worker' | wc -l",shell=True,capture_output=True,text=True).stdout
    return int(out.strip())
MAXB=int(os.environ.get('MAXB','4'))
LIMIT=int(os.environ.get('LIMIT','6'))
targets=sys.argv[1:]
g=unbuilt_graph(targets)
print('unbuilt',len(g),flush=True)
failed=set()
while True:
    g={m:d for m,d in g.items() if not isbuilt(m) and m not in failed}
    if not g: break
    front=[m for m,d in g.items() if all((x not in g) for x in d)]
    if not front: print('stuck',list(g)[:5]); break
    while nlean()>LIMIT: time.sleep(30)
    batch=front[:MAXB]
    t=time.time()
    r=subprocess.run(['lake','build']+batch,capture_output=True,text=True)
    ok=r.returncode==0
    print(('OK ' if ok else 'FAIL ')+' '.join(batch)+f' {time.time()-t:.0f}s',flush=True)
    if not ok:
        print(r.stdout[-3000:],r.stderr[-2000:],flush=True)
        for m in batch:
            if not isbuilt(m): failed.add(m)
print('failed',failed)
