# usage: pool.py LOG mod1 mod2 ...   builds each module with its own `lake build`, P at a time, respecting the lean count
import os, sys, subprocess, time
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
P=int(os.environ.get('P','4')); LIMIT=int(os.environ.get('LIMIT','6'))
log=open(sys.argv[1],'a',buffering=1)
mods=sys.argv[2:]
if len(mods)==1 and mods[0].startswith("@"): mods=open(mods[0][1:]).read().split()
def nlean():
    out=subprocess.run("ps -axo args= | grep -E '^[^ ]*/bin/lean ' | grep -v -- '--server' | grep -v -- '--worker' | wc -l",shell=True,capture_output=True,text=True).stdout
    return int(out.strip())
running={}
while mods or running:
    for m,(pr,t,f) in list(running.items()):
        if pr.poll() is not None:
            f.close()
            out=open(f.name).read()
            ok=pr.returncode==0
            log.write(('OK ' if ok else 'FAIL ')+m+f' {time.time()-t:.0f}s\n')
            if not ok: log.write(out[-2500:]+'\n')
            del running[m]
    if mods and len(running)<P and nlean()<=LIMIT:
        m=mods.pop(0)
        if os.environ.get('SKIPLOGGED') and os.path.exists(f'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/blog/{m}.log'): continue
        f=open(f'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/blog/{m}.log','w')
        pr=subprocess.Popen(['lake','build',m],stdout=f,stderr=subprocess.STDOUT)
        running[m]=(pr,time.time(),f)
        time.sleep(3)
        continue
    time.sleep(5)
log.write('DONE\n')
