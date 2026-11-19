"""Compiles the FLTRam tree laid out by layout.py, in dependency order, J modules at a time, each with the pinned `lean`
under `lake env` (LEAN_PATH: OUT first, then the workspace's), writing OUT/<module>.olean/.ilean and OUT/logs/<module>.out.
A module whose import failed is not tried. Already-built modules (olean newer than source and imports) are skipped.
Usage (repository root): python3 -I build.py SRC OUT J [MODULE ...]   (no MODULE: every file under SRC/FLTRam)"""
import concurrent.futures as cf, os, re, subprocess, sys, time

src, out, J = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3])
targets = sys.argv[4:]
os.makedirs(os.path.join(out, "logs"), exist_ok=True)
lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], capture_output=True, text=True, check=True).stdout.strip()
env = dict(os.environ, LEAN_PATH=out + ":" + lp)

mods = {}
for d, _, fs in os.walk(os.path.join(src, "FLTRam")):
    for f in fs:
        if f.endswith(".lean"):
            p = os.path.join(d, f); m = os.path.relpath(p, src)[:-5].replace("/", ".")
            mods[m] = p
deps = {m: [i for i in re.findall(r"^import (\S+)", open(p).read(), re.M) if i in mods] for m, p in mods.items()}
need = set()
st = list(targets or mods)
while st:
    m = st.pop()
    if m in need: continue
    need.add(m); st.extend(deps[m])

def olean(m): return os.path.join(out, m.replace(".", "/") + ".olean")
def fresh(m):
    o = olean(m)
    return os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(mods[m]) and all(
        os.path.exists(olean(d)) and os.path.getmtime(olean(d)) <= os.path.getmtime(o) for d in deps[m])

def build(m):
    o = olean(m); os.makedirs(os.path.dirname(o), exist_ok=True)
    t0 = time.time()
    r = subprocess.run(["lean", "--root=" + src, "-o", o, "-i", o[:-6] + ".ilean", mods[m]],
                       capture_output=True, text=True, env=env, cwd=src)
    open(os.path.join(out, "logs", m + ".out"), "w").write(r.stdout + r.stderr)
    ok = r.returncode == 0 and os.path.exists(o)
    if not ok and os.path.exists(o): os.remove(o)
    return m, ok, time.time() - t0

done, failed, blocked, running = set(), set(), set(), {}
for m in need:
    if fresh(m): done.add(m)
print(f"{len(need)} modules needed, {len(done)} already built", flush=True)
with cf.ThreadPoolExecutor(J) as ex:
    while True:
        for m in sorted(need - done - failed - blocked - set(running)):
            if any(d in failed or d in blocked for d in deps[m]): blocked.add(m); continue
            if len(running) < J and all(d in done for d in deps[m]): running[m] = ex.submit(build, m)
        if not running: break
        fin, _ = cf.wait(list(running.values()), return_when=cf.FIRST_COMPLETED)
        for f in fin:
            m, ok, dt = f.result(); del running[m]
            (done if ok else failed).add(m)
            print(("ok  " if ok else "FAIL"), f"{dt:7.1f}s", m, f"[{len(done)}/{len(need)}]", flush=True)
print(f"done {len(done)}, failed {len(failed)}, blocked {len(blocked)}", flush=True)
for m in sorted(failed): print("FAILED", m)
