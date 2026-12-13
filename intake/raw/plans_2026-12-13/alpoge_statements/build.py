"""Compiles src/Alpoge/*.lean (module names Alpoge.<File>) into .lake/alpoge_scratch/, N at a time, against this
repository's Mathlib (Lean v4.33.1, Mathlib 0df444a). The files do not import each other. Restartable: a module whose
.olean is newer than its source is skipped. Writes build_status.txt and <File>.out per module under out/ (empty = clean).
Usage (repository root): lake env /usr/bin/python3 -I intake/raw/plans_2026-12-13/alpoge_statements/build.py [jobs] [File]...
"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SRC = os.path.join(HERE, 'src'); OUT = os.path.join(ROOT, '.lake', 'alpoge_scratch'); LOG = os.path.join(HERE, 'out')
args = sys.argv[1:]
JOBS = int(args.pop(0)) if args and args[0].isdigit() else 4
names = args or sorted(f[:-5] for f in os.listdir(os.path.join(SRC, 'Alpoge')) if f.endswith('.lean'))
os.makedirs(os.path.join(OUT, 'Alpoge'), exist_ok=True); os.makedirs(LOG, exist_ok=True)
def one(n):
    src = os.path.join(SRC, 'Alpoge', n + '.lean'); o = os.path.join(OUT, 'Alpoge', n + '.olean')
    if os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(src):
        return n, 0, 0.0, None
    t0 = time.time()
    r = subprocess.run(['lean', '-DautoImplicit=false', '--root=' + SRC, '-o', o, '-i', o[:-6] + '.ilean', src],
                       capture_output=True, text=True)
    out = (r.stdout + r.stderr).replace(SRC + os.sep, '')
    open(os.path.join(LOG, n + '.out'), 'w').write(out)
    return n, r.returncode, time.time() - t0, out
res = list(ThreadPoolExecutor(JOBS).map(one, names))
ok = [n for n, rc, _, _ in res if rc == 0]; bad = [n for n, rc, _, _ in res if rc != 0]
open(os.path.join(HERE, 'build_status.txt'), 'w').write(
    f"{len(ok)}/{len(names)} built; failed: {' '.join(bad) or 'none'}\n" + ''.join(f"{n}\t{dt:.0f} s\t{rc}\n" for n, rc, dt, _ in res))
print(open(os.path.join(HERE, 'build_status.txt')).read().split('\n')[0])
