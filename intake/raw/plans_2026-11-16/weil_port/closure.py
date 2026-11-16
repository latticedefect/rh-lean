"""Import closure of AxiomMath/Weil over a Stacks source tree. Usage: python3 -I closure.py <weil_root> <stacks_root> <out>"""
import re, sys, os
weil, stacks, out = sys.argv[1:4]
IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
def path(root, m): return os.path.join(root, *m.split('.')) + '.lean'
def imports(p):
    # the header only: `module`, `prelude`, imports, blank lines and comments before the first other line
    out, block = [], False
    with open(p, encoding='utf-8') as f:
        for line in f:
            s = line.strip()
            if block:
                if '-/' in s: block = False
                continue
            if s.startswith('/-'):
                block = '-/' not in s[2:]; continue
            if not s or s.startswith('--') or s in ('module', 'prelude'): continue
            m = IMP.match(line)
            if not m: break
            out.append(m.group(1))
    return out
seen, todo, missing = {}, [], set()
for d, _, fs in os.walk(os.path.join(weil, 'Weil')):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f); m = os.path.relpath(p, weil)[:-5].replace(os.sep, '.')
            todo.append((m, weil))
todo.append(('Weil', weil))
while todo:
    m, r = todo.pop()
    if m in seen: continue
    p = path(r, m)
    if not os.path.exists(p): missing.add(m); continue
    seen[m] = r
    for i in imports(p):
        top = i.split('.')[0]
        if top in ('Mathlib', 'Batteries', 'Lean', 'Init', 'Std', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'ImportGraph'): continue
        if top == 'Weil': todo.append((i, weil))
        else: todo.append((i, stacks))
with open(out, 'w') as f:
    for m in sorted(seen): f.write(f"{m}\t{seen[m]}\n")
print('modules', len(seen), 'weil', sum(1 for r in seen.values() if r == weil), 'stacks', sum(1 for r in seen.values() if r == stacks), 'missing', sorted(missing)[:20], len(missing))
