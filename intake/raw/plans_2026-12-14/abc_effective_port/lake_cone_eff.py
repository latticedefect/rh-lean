"""Builds the import cone of root modules of a port library in the tree with `lake build`, a few modules at a time.

CLAUDE.md (2026-12-13): build one target with its dependencies already built, at most 4 unbuilt modules in its closure.
So this walks the cone in import order and calls `lake build m1 … mk` (k ≤ BATCH) on modules whose dependencies inside
the library are already built. A failing module blocks its dependents. Writes, next to this script:
<tag>_status.txt (progress), <tag>_failures.log (lake's output for each failing batch, first 120 lines per module).
Usage (repository root):
  /usr/bin/python3 -I intake/raw/plans_2026-12-12/openai_erh/port/lake_cone.py <srcDir> <tag> <batch> <root module>...
  e.g. … lake_cone.py Ports/OpenaiErh glb 4 OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
Restartable: a module whose .olean in .lake/build/lib/lean is newer than its source and its dependencies' counts as built.
"""
import os, re, subprocess, sys, time
HERE = '/private/tmp/claude-501/s/824713970963/scratchpad/abceff_tools'
ROOT = '/Users/tomblackburn/Developer/rh-lean'
src_dir, tag, batch = sys.argv[1], sys.argv[2], int(sys.argv[3])
roots = sys.argv[4:]
SRC = os.path.join(ROOT, src_dir)
OUT = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean')
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(\S+)')
mods = {}
for d, _, fs in os.walk(SRC):
    for f in fs:
        if f.endswith('.lean'):
            mods[os.path.relpath(os.path.join(d, f), SRC)[:-5].replace(os.sep, '.')] = os.path.join(d, f)
def imports(m):
    out = []
    for l in open(mods[m], encoding='utf-8', errors='replace'):
        mm = IMP.match(l)
        if mm and mm.group(1) in mods: out.append(mm.group(1))
    return out
deps, cone, stack = {}, set(), list(roots)
while stack:
    m = stack.pop()
    if m in cone: continue
    cone.add(m); deps[m] = imports(m); stack.extend(deps[m])
def olean(m): return os.path.join(OUT, *m.split('.')) + '.olean'
def fresh(m):
    o = olean(m)
    if not os.path.exists(o): return False
    t = os.path.getmtime(o)
    return t >= os.path.getmtime(mods[m]) and all(os.path.exists(olean(d)) and os.path.getmtime(olean(d)) <= t for d in deps[m])
done = {m for m in cone if False}
failed, blocked = set(), set()
st = os.path.join(HERE, f'{tag}_status.txt'); fl = open(os.path.join(HERE, f'{tag}_failures.log'), 'a')
t0 = time.time(); calls = 0
def status(final=False):
    open(st, 'w').write(f"{'FINAL' if final else 'running'} {roots}: {len(done)}/{len(cone)} built, {len(failed)} failed, "
                        f"{len(blocked)} blocked, {calls} lake calls, {time.time() - t0:.0f} s, batch {batch}\n")
# mark the already-built ones in import order
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for d in deps[m]: visit(d)
    order.append(m)
for r in roots: visit(r)
for m in order:
    if all(d in done for d in deps[m]) and fresh(m): done.add(m)
while True:
    ready = [m for m in order if m not in done and m not in failed and m not in blocked and all(d in done for d in deps[m])]
    if not ready: break
    group = ready[:batch]
    while True:  # wait while more than 6 Lean compiles run (ps args, not comm: comm truncates)
        ps = subprocess.run(['ps', '-axo', 'args='], capture_output=True, text=True).stdout.splitlines()
        n = sum(1 for l in ps if l.split() and l.split()[0].endswith('/lean') and '--server' not in l and '--worker' not in l)
        other = any('lake build' in l for l in ps)  # another agent's build in this checkout: wait for it
        if n + len(group) <= 6 and not other: break
        time.sleep(30)
    start = time.time(); calls += 1
    r = subprocess.run(['lake', 'build'] + group, cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    for m in group:
        if os.path.exists(olean(m)) and os.path.getmtime(olean(m)) >= start - 1: done.add(m)
        elif r.returncode == 0 and fresh(m): done.add(m)
        else:
            failed.add(m)
            lines = out.splitlines()
            keep = [l for l in lines if m in l or l.startswith('error') or ': error' in l][:120]
            fl.write(f"== {m} (lake exit {r.returncode})\n" + '\n'.join(keep) + '\n'); fl.flush()
    # block dependents of failures
    changed = True
    while changed:
        changed = False
        for m in order:
            if m not in blocked and m not in failed and any(d in failed or d in blocked for d in deps[m]):
                blocked.add(m); changed = True
    status()
status(final=True)
print(open(st).read())
