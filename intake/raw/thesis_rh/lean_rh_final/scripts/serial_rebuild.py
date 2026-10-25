#!/usr/bin/env python3
"""Serialized deps-first full rebuild — the worker limit for a Lake without a jobs flag.

Usage (from lean_rh_final):  python3 scripts/serial_rebuild.py DEPENDENCY_MAP_<date>.json [--fresh]

Builds every project module with ONE plain `lake build <M>` in deps-first topological order (Kahn
over the map's import graph, edited files re-read from disk), so each step compiles at most one
module (its deps are already fresh). LEAN_NUM_THREADS=2 caps threads per process. A module that
fails is logged with its errors; everything downstream of it is SKIPPED (never re-attempted).
Resumable: scripts/_rebuild/state.json marks OK modules; --fresh clears it.
Log: scripts/_rebuild/rebuild.log. Validated 2026-09-03 (303 modules; found the LeeYangBridge
stale-olean defect that `--old` builds had hidden)."""
import json, subprocess, time, os, sys
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(ROOT)
if len(sys.argv)<2: sys.exit(__doc__)
MAP=sys.argv[1]; FRESH="--fresh" in sys.argv
OUT=os.path.join(ROOT,"scripts","_rebuild"); os.makedirs(OUT,exist_ok=True)
LOG=os.path.join(OUT,"rebuild.log"); STATE=os.path.join(OUT,"state.json")
mods=json.load(open(MAP))["modules"]
def path_of(n): return n.replace(".","/")+".lean"
def rd(p): return [l.split()[1] for l in open(p) if l.startswith("import ")]
for n in list(mods):                       # re-read imports from disk (edits since the map)
    if os.path.exists(path_of(n)): mods[n]["imports"]=rd(path_of(n))
for lib in ("RiemannHypothesis","ClassicalRH","RHClose"):   # modules newer than the map
    for dp,_,fs in os.walk(lib):
        for f in fs:
            if f.endswith(".lean"):
                n=os.path.join(dp,f)[:-5].replace("/",".")
                mods.setdefault(n,{})["imports"]=rd(os.path.join(dp,f))
    if os.path.exists(lib+".lean"): mods.setdefault(lib,{})["imports"]=rd(lib+".lean")
def imps(n): return [x for x in mods[n].get("imports",[]) if x in mods]
indeg={n:len(set(imps(n))) for n in mods}; rev={n:set() for n in mods}
for n in mods:
    for d in set(imps(n)): rev[d].add(n)
order=[]; ready=sorted(n for n in mods if indeg[n]==0)
while ready:
    n=ready.pop(0); order.append(n)
    for u in sorted(rev[n]):
        indeg[u]-=1
        if indeg[u]==0: ready.append(u); ready.sort()
assert len(order)==len(mods), "import cycle?"
state={} if FRESH or not os.path.exists(STATE) else json.load(open(STATE))
def log(s):
    with open(LOG,"a") as f: f.write(s+"\n")
log(f"START {time.strftime('%F %T')} modules={len(order)} todo={sum(1 for n in order if state.get(n)!='OK')}")
env=dict(os.environ, LEAN_NUM_THREADS="2")
for i,M in enumerate(order,1):
    if state.get(M)=="OK": continue
    bad=[d for d in imps(M) if state.get(d) in ("FAIL","SKIP")]
    if bad:
        state[M]="SKIP"; log(f"{i} {M} SKIP (downstream of {','.join(x.split('.')[-1] for x in bad)})")
        json.dump(state,open(STATE,"w")); continue
    t0=time.time()
    r=subprocess.run(["timeout","1500","lake","build",M],capture_output=True,text=True,env=env)
    dt=int(time.time()-t0); out=r.stdout+r.stderr
    if r.returncode!=0:
        state[M]="FAIL"; log(f"{i} {M} FAIL rc={r.returncode} {dt}s")
        for l in out.splitlines():
            if "error" in l.lower() and "linter" not in l: log("    "+l[:200])
    else:
        state[M]="OK"; log(f"{i} {M} {'COMPILED' if f'Built {M}' in out else 'replayed'} {dt}s")
    json.dump(state,open(STATE,"w"))
ok=sum(1 for v in state.values() if v=="OK"); fl=[k for k,v in state.items() if v=="FAIL"]; sk=[k for k,v in state.items() if v=="SKIP"]
log(f"DONE {time.strftime('%F %T')} ok={ok} fail={len(fl)} skip={len(sk)}"); log("FAILED: "+", ".join(fl)); log("SKIPPED: "+", ".join(sk))
print(open(LOG).read().splitlines()[-3])
