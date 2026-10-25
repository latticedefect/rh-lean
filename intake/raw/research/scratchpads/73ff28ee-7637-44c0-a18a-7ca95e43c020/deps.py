import re, os, sys, collections
root = 'OAI'
def path(mod): return mod.replace('.', '/') + '.lean'
imports = {}
for dp, dn, fn in os.walk(root):
    for f in fn:
        if f.endswith('.lean'):
            p = os.path.join(dp, f); m = p[:-5].replace('/', '.')
            imports[m] = [l.split()[1] for l in open(p) if l.startswith('import ')]
def closure(m):
    seen = set(); st = [m]
    while st:
        x = st.pop()
        if x in seen or x not in imports: continue
        seen.add(x); st.extend(imports[x])
    return seen
target = sys.argv[1]
pats = [r'17 */ *48', r'23 */ *48', r'13 */ *16', r'11 */ *16', r'3 */ *16', r'1 */ *48', r'7 */ *8\b', r'5 */ *6\b', r'1 */ *6\b', r'1 */ *8\b']
cl = closure(target)
rows = []
for m in sorted(cl):
    txt = open(path(m)).read()
    hits = {p: len(re.findall(p, txt)) for p in pats}
    tot = sum(hits[p] for p in pats[:7])
    if tot: rows.append((m, tot, txt.count('\n'), hits))
print('closure size', len(cl), 'files with OpenAI-specific constants', len(rows), 'lines in those', sum(r[2] for r in rows))
for r in sorted(rows, key=lambda r: -r[1])[:200]:
    print(r[1], r[2], r[0].replace('OAI.NumberTheory.DirichletL.', ''))
