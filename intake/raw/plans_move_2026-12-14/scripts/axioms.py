# axioms.py <plan folder key e.g. plans_2026-12-12/von_koch> : writes scratch Lean, runs it, writes MOVED_axioms.out, prints verdict
import os, sys, json, re, subprocess, time
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
plans=json.load(open(W+'plans.json'))
key=sys.argv[1]
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
srcs=[s for s in plans if s.startswith('intake/raw/'+key+'/') and os.path.exists(plans[s]['path'])]
mods=[plans[s]['mod'] for s in srcs]
nb=[m for m in mods if not built(m)]
if nb: print('NOT BUILT', nb[:5], len(nb)); sys.exit(2)
thms=[]
for s in srcs:
    for t in plans[s]['thms']:
        thms.append(t)
lean=W+'ax/'+key.replace('/','__')+'.lean'
with open(lean,'w') as f:
    for m in mods: f.write(f'import {m}\n')
    f.write('\n')
    for t in thms: f.write(f'#print axioms {t}\n')
def nlean():
    return int(subprocess.run("ps -axo args= | grep -E '^[^ ]*/bin/lean ' | grep -v -- '--server' | grep -v -- '--worker' | wc -l",shell=True,capture_output=True,text=True).stdout.strip())
while nlean()>6: time.sleep(20)
r=subprocess.run(['lake','env','lean',lean],capture_output=True,text=True)
out=r.stdout+r.stderr
outp='intake/raw/'+key+'/MOVED_axioms.out'
if subprocess.run(['git','ls-files','--error-unmatch','--',outp],capture_output=True).returncode==0:
    print('TRACKED, not written:',outp); sys.exit(3)
open(outp,'w').write(out)
ok=set(['propext','Classical.choice','Quot.sound'])
bad=[]; n=0
for m in re.finditer(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", out):
    n+=1
    ax=set(a.strip() for a in m.group(2).replace('\n',' ').split(','))
    if not ax<=ok: bad.append((m.group(1),ax-ok))
n+=len(re.findall(r"does not depend on any axioms", out))
errs=[l for l in out.split('\n') if re.search(r'(^|: )error', l)]
printed=n
print(f'{key}: {len(mods)} modules, {len(thms)} theorems, {n} printed, bad={bad[:5]}, errors={len(errs)}', errs[:3])
