"""Builds the copied part of grh-compact's cone of `sphericalCompat_std` (src/, module names = paths under src/) into
.lake/rho_delta_scratch/, module by module with `lean -o`, in import order, N at a time, against this repository's
Mathlib (Lean v4.33.1, Mathlib 0df444a; grh-compact pins v4.35.0 and Mathlib 56a00585, so failures are the drift to
repair). The other 80 modules of the cone are the glued-genus port (plans_2026-12-12/glued_genus/grh_port), read from
their oleans in .lake/grh_port_scratch/ (built by that folder's build.py when missing), never copied twice: they are
symlinked into .lake/rho_delta_scratch/, since Lean looks for the package `Lib` under one search-path entry.
Options are grh-compact's lakefile.toml: --tstack=400000, autoImplicit=false, relaxedAutoImplicit=false,
maxSynthPendingDepth=3, pp.unicode.fun=true, maxHeartbeats=4000000. Adapted from glued_genus/grh_port/build.py.
Restartable: a module whose .olean is newer than its source and than its imports' .oleans is skipped.
Writes build_status.txt (progress), build_times.tsv (seconds per module), build_failures.log (first 80 lines of each failure).
Usage (repository root), alone and at 2 jobs (6 jobs beside other builds ran the machine out of memory):
lake env /usr/bin/python3 -I intake/raw/plans_2026-12-13/rho_delta/grh_port/build.py 2"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
SRC = os.path.join(HERE, 'src')
OUT = os.path.join(ROOT, '.lake', 'rho_delta_scratch')
PRE = os.path.join(ROOT, '.lake', 'grh_port_scratch')
PRE_SRC = os.path.join(ROOT, 'intake', 'raw', 'plans_2026-12-12', 'glued_genus', 'grh_port', 'src')
JOBS = int(sys.argv[1]) if len(sys.argv) > 1 else 2
IMP = re.compile(r'^\s*import\s+(\S+)')
BASE = ['--tstack=400000', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
        '-Dpp.unicode.fun=true', '-DmaxHeartbeats=4000000']
def scan(root):
    out = {}
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.lean'):
                rel = os.path.relpath(os.path.join(d, f), root)[:-5]
                out[rel.replace(os.sep, '.')] = os.path.join(d, f)
    return out
mods = scan(SRC)
pre = scan(PRE_SRC)
def olean_in(base, m): return os.path.join(base, *m.split('.')) + '.olean'
missing_pre = [m for m in pre if not os.path.exists(olean_in(PRE, m))]
if missing_pre:
    sys.exit(f"{len(missing_pre)} glued_genus/grh_port modules unbuilt in {PRE}; run that folder's build.py first")
# Lean resolves the package root `Lib` in one search-path entry only, so the 80 reused oleans are symlinked into OUT.
for m in pre:
    for ext_ in ('.olean', '.ilean'):
        src_ = olean_in(PRE, m)[:-6] + ext_
        dst_ = olean_in(OUT, m)[:-6] + ext_
        if os.path.exists(src_) and not os.path.islink(dst_):
            os.makedirs(os.path.dirname(dst_), exist_ok=True)
            if os.path.exists(dst_): os.remove(dst_)
            os.symlink(src_, dst_)
deps, ext = {}, {}
for m, p in mods.items():
    ds, es = [], []
    with open(p, encoding='utf-8', errors='replace') as fh:
        for l in fh:
            s = l.strip()
            if not s or s.startswith('--'): continue
            mm = IMP.match(l)
            if mm:
                i = mm.group(1)
                if i in mods: ds.append(i)
                elif i in pre: es.append(i)
                continue
            if s.startswith('/-') or s.startswith('module') or s.startswith('prelude'): continue
            break
    deps[m], ext[m] = ds, es
def olean(m): return olean_in(OUT, m)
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
    return (t >= os.path.getmtime(mods[m])
            and all(os.path.exists(olean(d)) and os.path.getmtime(olean(d)) <= t for d in deps[m])
            and all(os.path.getmtime(olean_in(PRE, e)) <= t for e in ext[m]))
def compile_one(m):
    o = olean(m); os.makedirs(os.path.dirname(o), exist_ok=True)
    args = ['lean'] + BASE + ['--root=' + SRC, '-o', o, '-i', o[:-6] + '.ilean', mods[m]]
    t0 = time.time()
    r = subprocess.run(args, env=env, capture_output=True, text=True)
    return m, r.returncode, time.time() - t0, (r.stdout + r.stderr)
pending = {m: len(deps[m]) for m in mods}
ready = [m for m in mods if pending[m] == 0]
done = failed = blocked = skipped = 0
dead = set()
t_start = time.time()
def status(final=False):
    st.seek(0); st.truncate()
    st.write(f"{'FINAL' if final else 'running'}: {done + skipped}/{len(mods)} built ({skipped} already fresh), {failed} failed, "
             f"{blocked} blocked by a failure, {time.time() - t_start:.0f} s, jobs {JOBS}\n"); st.flush()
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
                fl.write(f"== {m} (exit {rc}, {dt:.0f} s)\n" + '\n'.join(out.splitlines()[:80]) + '\n'); fl.flush()
                release(m, False)
        status()
status(final=True)
print(open(os.path.join(HERE, 'build_status.txt')).read())
