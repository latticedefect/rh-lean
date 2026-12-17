import os, sys, subprocess, re, time
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
def nlean():
    return int(subprocess.run("ps -axo args= | grep -E '^[^ ]*/bin/lean ' | grep -v -- '--server' | grep -v -- '--worker' | wc -l",shell=True,capture_output=True,text=True).stdout.strip())
mods=[l.strip() for l in open(sys.argv[1]) if l.strip()]
for m in mods:
    if built(m): continue
    while nlean()>6: time.sleep(20)
    r=subprocess.run(['lake','build',m],capture_output=True,text=True)
    out=r.stdout+r.stderr
    open(W+'blog/'+m+'.log','w').write(out)
    errs=[l for l in out.split('\n') if l.startswith('error:') and 'build failed' not in l and 'exited with code' not in l]
    print(('OK ' if r.returncode==0 else 'FAIL ')+m, '|', ' || '.join(e[:220] for e in errs[:3]), flush=True)
