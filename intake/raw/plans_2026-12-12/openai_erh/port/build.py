"""Builds the copied openai/math cone in src/ (module names = paths under src/) into .lake/oai_port_scratch/, module by
module with `lean -o`, in import order, N at a time, against this repository's Mathlib (Lean v4.33.1, Mathlib 0df444a;
openai/math pins v4.34.1 and Mathlib d13f23b7, so failures are the drift to repair, each repair marked `-- PORT:`).
Their lakefile sets only autoImplicit=false. Adapted from ../../glued_genus/grh_port/build.py.
Only the cones of the given root modules are built (default: the whole of src/).
Restartable: a module whose .olean is newer than its source and than its imports' .oleans is skipped.
Writes build_status.txt (progress), build_times.tsv (seconds per module), build_failures.log (first 60 lines of each failure).
Usage (repository root): lake env /usr/bin/python3 -I intake/raw/plans_2026-12-12/openai_erh/port/build.py [jobs] [root module]...
"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
SRC = os.path.join(HERE, 'src')
OUT = os.path.join(ROOT, '.lake', 'oai_port_scratch')
args = sys.argv[1:]
JOBS = int(args.pop(0)) if args and args[0].isdigit() else 10
ROOTS = args
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)')
BASE = ['--tstack=400000', '-DautoImplicit=false']
mods = {}
for d, _, fs in os.walk(SRC):
    for f in fs:
        if f.endswith('.lean'):
            rel = os.path.relpath(os.path.join(d, f), SRC)[:-5]
            mods[rel.replace(os.sep, '.')] = os.path.join(d, f)
deps = {}
for m, p in mods.items():
    ds = []
    with open(p, encoding='utf-8', errors='replace') as fh:
        text = re.sub(r'/-.*?-/', '', fh.read(), flags=re.S)  # header comments may come before the imports
        for l in text.split('\n'):
            s = l.strip()
            if not s or s.startswith('--'): continue
            mm = IMP.match(l)
            if mm:
                if mm.group(1) in mods: ds.append(mm.group(1))
                continue
            if s.startswith('/-') or s.startswith('module') or s.startswith('prelude'): continue
            break
    deps[m] = ds
if ROOTS:
    keep, st_ = set(), list(ROOTS)
    while st_:
        m = st_.pop()
        if m in keep: continue
        keep.add(m); st_.extend(deps[m])
    mods = {m: p for m, p in mods.items() if m in keep}
    deps = {m: deps[m] for m in mods}
def olean(m): return os.path.join(OUT, *m.split('.')) + '.olean'
rdeps = {m: [] for m in mods}
for m, ds in deps.items():
    for d in ds: rdeps[d].append(m)
env = dict(os.environ)
env['LEAN_PATH'] = OUT + os.pathsep + env.get('LEAN_PATH', '')
st = open(os.path.join(HERE, 'build_status.txt'), 'w')
tm = open(os.path.join(HERE, 'build_times.tsv'), 'a')
fl = open(os.path.join(HERE, 'build_failures.log'), 'a')
def fresh(m):
    o = olean(m)
    if not os.path.exists(o): return False
    t = os.path.getmtime(o)
    return t >= os.path.getmtime(mods[m]) and all(os.path.exists(olean(d)) and os.path.getmtime(olean(d)) <= t for d in deps[m])
def compile_one(m):
    o = olean(m); os.makedirs(os.path.dirname(o), exist_ok=True)
    a = ['lean'] + BASE + ['--root=' + SRC, '-o', o, '-i', o[:-6] + '.ilean', mods[m]]
    t0 = time.time()
    r = subprocess.run(a, env=env, capture_output=True, text=True)
    return m, r.returncode, time.time() - t0, (r.stdout + r.stderr)
pending = {m: len(deps[m]) for m in mods}
ready = [m for m in mods if pending[m] == 0]
done = failed = blocked = skipped = 0
dead = set()
t_start = time.time()
def status(final=False):
    st.seek(0); st.truncate()
    st.write(f"{'FINAL' if final else 'running'} {ROOTS or 'all'}: {done + skipped}/{len(mods)} built ({skipped} already fresh), "
             f"{failed} failed, {blocked} blocked by a failure, {time.time() - t_start:.0f} s, jobs {JOBS}\n"); st.flush()
def release(m, ok):
    global blocked
    for r in rdeps[m]:
        if not ok:
            if r not in dead:
                dead.add(r); blocked += 1; release(r, False)
        else:
            pending[r] -= 1
            if pending[r] == 0 and r not in dead: ready.append(r)
with ThreadPoolExecutor(JOBS) as ex:
    running = set()
    while ready or running:
        while ready and len(running) < JOBS:
            m = ready.pop()
            if fresh(m):
                skipped += 1; release(m, True); continue
            running.add(ex.submit(compile_one, m))
        if not running: continue
        fin, running = wait(running, return_when=FIRST_COMPLETED)
        for f in fin:
            m, rc, dt, out = f.result()
            tm.write(f"{m}\t{dt:.1f}\t{rc}\n"); tm.flush()
            if rc == 0:
                done += 1; release(m, True)
            else:
                failed += 1; dead.add(m)
                fl.write(f"== {m} (exit {rc}, {dt:.0f} s)\n" + '\n'.join(out.splitlines()[:60]) + '\n'); fl.flush()
                release(m, False)
        status()
status(final=True)
print(open(os.path.join(HERE, 'build_status.txt')).read())
