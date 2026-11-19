#!/usr/bin/env python3
# Import closure of FLT theorem files (anthropics/fermats-last-theorem @ 6e837e753555), fetched as data into
# .lake/flt_es/src (raw.githubusercontent.com). Reads only the `import` lines. Usage:
#   /usr/bin/python3 -I closure.py <cache-dir> <vendored.txt> <out-prefix> <Thm_file> ...
import os, re, sys, subprocess
from concurrent.futures import ThreadPoolExecutor
REV = '6e837e753555'
URL = 'https://raw.githubusercontent.com/anthropics/fermats-last-theorem/' + REV + '/'
cache, vend, out = sys.argv[1], sys.argv[2], sys.argv[3]
roots = sys.argv[4:]
vendored = set(l.strip() for l in open(vend) if l.strip())
def fetch(p):
    f = os.path.join(cache, p)
    if os.path.exists(f) and os.path.getsize(f) > 0: return p
    os.makedirs(os.path.dirname(f), exist_ok=True)
    r = subprocess.run(['curl', '-sfL', '--retry', '3', '-o', f, URL + p])
    if r.returncode != 0: print('FETCH FAILED', p, file=sys.stderr)
    return p
IMP = re.compile(r'^import (\S+)', re.M)
def imports(p):
    t = open(os.path.join(cache, p), encoding='utf-8', errors='replace').read()
    res = []
    for m in IMP.findall(t):
        if m.startswith(('Mathlib', 'Lean', 'Std', 'Batteries', 'Aesop', 'Qq', 'Plausible')): continue
        res.append(m.replace('.', '/') + '.lean')
    return res
seen = set(); frontier = list(roots)
with ThreadPoolExecutor(24) as ex:
    while frontier:
        frontier = [p for p in dict.fromkeys(frontier) if p not in seen]
        seen.update(frontier)
        list(ex.map(fetch, frontier))
        nxt = []
        for p in frontier:
            if os.path.exists(os.path.join(cache, p)): nxt += imports(p)
        frontier = nxt
seen = sorted(seen)
new = [p for p in seen if p not in vendored and p != 'P2M/Util.lean']
open(out + '_closure.txt', 'w').write('\n'.join(seen) + '\n')
open(out + '_new.txt', 'w').write('\n'.join(new) + '\n')
def lines(ps): return sum(open(os.path.join(cache, p), 'rb').read().count(b'\n') for p in ps if os.path.exists(os.path.join(cache, p)))
def size(ps): return sum(os.path.getsize(os.path.join(cache, p)) for p in ps if os.path.exists(os.path.join(cache, p)))
print('closure', len(seen), 'files', lines(seen), 'lines', size(seen), 'bytes')
print('already vendored', len([p for p in seen if p in vendored]))
print('new', len(new), 'files', lines(new), 'lines', size(new), 'bytes')
