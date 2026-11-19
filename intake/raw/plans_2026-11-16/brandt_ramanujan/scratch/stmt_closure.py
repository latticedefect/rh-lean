#!/usr/bin/env python3
# Statement closure: the imports of the given Thm files minus each file's own P2M/Sol import, closed transitively.
# Reads the cache written by closure.py (fetching any missing file). Usage: stmt_closure.py <cache> <vendored.txt> <Thm> ...
import os, re, sys, subprocess
cache, vend = sys.argv[1], sys.argv[2]; roots = sys.argv[3:]
URL = 'https://raw.githubusercontent.com/anthropics/fermats-last-theorem/6e837e753555/'
vendored = set(l.strip() for l in open(vend) if l.strip())
IMP = re.compile(r'^import (\S+)', re.M)
def get(p):
    f = os.path.join(cache, p)
    if not (os.path.exists(f) and os.path.getsize(f) > 0):
        os.makedirs(os.path.dirname(f), exist_ok=True); subprocess.run(['curl', '-sfL', '-o', f, URL + p])
    return open(f, encoding='utf-8', errors='replace').read()
def imps(p):
    return [m.replace('.', '/') + '.lean' for m in IMP.findall(get(p))
            if not m.startswith(('Mathlib', 'Lean', 'Std', 'Batteries', 'Aesop', 'Qq', 'Plausible'))]
seen = set(); todo = []
for r in roots:
    own = 'P2M/Sol/S_' + os.path.basename(r)[len('Thm_'):]
    todo += [i for i in imps(r) if i != own]
while todo:
    p = todo.pop()
    if p in seen: continue
    seen.add(p); todo += imps(p)
new = sorted(p for p in seen if p not in vendored and p != 'P2M/Util.lean')
print('statement closure', len(seen), 'files; not vendored', len(new),
      '(', sum(1 for p in new if p.startswith('Definitions/')), 'Definitions,',
      sum(1 for p in new if p.startswith('Theorems/')), 'Theorems,', sum(1 for p in new if p.startswith('P2M/')), 'Sol )')
print('\n'.join(new) if '-v' in os.environ.get('V', '') else '')
