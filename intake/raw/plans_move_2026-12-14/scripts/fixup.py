# fixup.py: for moved modules (not qi5 chunks/Cover5/QiLevelSix) without olean: diag; expand+rebuild once; unmove on failure
import os, sys, json, subprocess, re, time
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
EXCL=('Vendor.Whole.Nov12.QiLevelFive.','Vendor.Whole.Nov16.QiCriterion.')
def pending():
    mv=json.load(open(W+'moved_map.json'))
    return [m for m in mv.values() if not m.startswith(EXCL) and os.path.exists(m.replace('.','/')+'.lean') and not built(m)]
def build(mods):
    open(W+'fix_targets.txt','w').write('\n'.join(mods)+'\n')
    subprocess.run(['/usr/bin/python3',W+'buildchain.py']+mods,env=dict(os.environ,MAXB='4',LIMIT='6'),stdout=open(W+'fixup_build.log','a'),stderr=subprocess.STDOUT)
def first_error(m):
    r=subprocess.run(['lake','build',m],capture_output=True,text=True)
    out=r.stdout+r.stderr
    open(W+'blog/'+m+'.log','w').write(out)
    errs=[l for l in out.split('\n') if l.startswith('error:') and 'build failed' not in l and 'exited with code' not in l]
    return r.returncode==0, errs
p=pending(); print('pending',len(p),flush=True)
build(p)
p=pending(); print('after build',len(p),flush=True)
# expand those with unknown-identifier errors
redo=[]
for m in p:
    ok,errs=first_error(m)
    if ok: continue
    if any(re.search(r'Unknown identifier|does not contain|Unknown constant|unknown constant',e) for e in errs) and m.replace('.','/')+'.lean' and errs and m.replace('.','/') in errs[0]:
        redo.append(m)
open(W+'fix_redo.txt','w').write('\n'.join(redo)+'\n')
if redo:
    subprocess.run(['/usr/bin/python3',W+'redo.py',W+'fix_redo.txt'])
    build(redo)
# remaining failures: unmove (cascade) with first error, deepest first
for _ in range(3):
    p=pending()
    if not p: break
    for m in p:
        if built(m) or not os.path.exists(m.replace('.','/')+'.lean'): continue
        ok,errs=first_error(m)
        if ok: continue
        own=[e for e in errs if m.replace('.','/')+'.lean' in e]
        if not own and errs:
            continue  # fails in a dependency; handled when that dependency is unmoved
        e=(own or errs or ['unknown'])[0]
        e=re.sub(r'^error: \S+?:(\d+:\d+): ',r'\1 ',e)[:200]
        subprocess.run(['/usr/bin/python3',W+'unmove.py',m,'fails to compile: '+e])
print('final pending',pending(),flush=True)
