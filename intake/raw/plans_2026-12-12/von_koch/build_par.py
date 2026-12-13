"""Compiles the repository-local import closure of the given Lean files into .lake/von_koch_scratch/, in parallel, each
module once its imports are built (skipped when its .olean exists). A Theorems/ file is compiled from a copy without
`import Architect` and its `blueprint` attribute (Architect is not built here). Writes build_par.log in the scratch folder.
Usage (repository root): lake env /usr/bin/python3 -I intake/raw/plans_2026-12-12/von_koch/build_par.py JOBS FILE.lean ..."""
import os
import re
import subprocess
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

ROOT = os.getcwd()
OUT = os.path.join(ROOT, '.lake', 'von_koch_scratch')
JOBS = int(sys.argv[1])
roots = sys.argv[2:]
IMP = re.compile(r'^\s*import\s+(\S+)')

deps = {}


def visit(path):
    if path in deps:
        return
    ds = []
    with open(path, encoding='utf-8') as fh:
        for line in fh:
            m = IMP.match(line)
            if m:
                dep = m.group(1).replace('.', '/') + '.lean'
                if os.path.exists(dep):
                    ds.append(dep)
    deps[path] = ds
    for d in ds:
        visit(d)


for r in roots:
    visit(r)

env = dict(os.environ)
env['LEAN_PATH'] = OUT + os.pathsep + env.get('LEAN_PATH', '')
log = open(os.path.join(OUT, 'build_par.log'), 'a')


def olean(path):
    return os.path.join(OUT, path[:-5] + '.olean')


def compile_one(path):
    m = path[:-5]
    os.makedirs(os.path.dirname(os.path.join(OUT, m)), exist_ok=True)
    root, src = '.', path
    if path.startswith('Theorems/'):
        src = os.path.join(OUT, 'src', path)
        os.makedirs(os.path.dirname(src), exist_ok=True)
        text = open(path, encoding='utf-8').read()
        text = re.sub(r'(?m)^import Architect\n', '', text)
        text = re.sub(r'@\[blueprint "[^"]*"\] *', '', text)
        text = re.sub(r'@\[blueprint "[^"]*", *', '@[', text)
        open(src, 'w', encoding='utf-8').write(text)
        root = os.path.join(OUT, 'src')
    t0 = time.time()
    r = subprocess.run(['lean', '--root=' + root, '-o', olean(path), '-i', os.path.join(OUT, m + '.ilean'), src],
                       env=env, capture_output=True, text=True)
    return path, r.returncode, time.time() - t0, (r.stdout + r.stderr)[-3000:]


done = {p for p in deps if os.path.exists(olean(p))}
todo = [p for p in deps if p not in done]
running = {}
failed = []
start = time.time()
with ThreadPoolExecutor(max_workers=JOBS) as ex:
    while todo or running:
        ready = [p for p in todo if all(d in done for d in deps[p])]
        for p in ready[: max(0, JOBS - len(running))]:
            todo.remove(p)
            running[ex.submit(compile_one, p)] = p
        if not running:
            break
        fin, _ = wait(list(running), return_when=FIRST_COMPLETED)
        for fut in fin:
            p = running.pop(fut)
            path, rc, dt, out = fut.result()
            if rc == 0:
                done.add(path)
                log.write(f'ok {dt:6.0f}s {path}\n')
            else:
                failed.append(path)
                log.write(f'FAIL {path}\n{out}\n')
                todo = [t for t in todo if path not in deps[t]]
            log.flush()
print(f'built {len(done)} of {len(deps)}, failed {len(failed)}, {time.time() - start:.0f} s')
for f in failed:
    print('FAIL', f)
