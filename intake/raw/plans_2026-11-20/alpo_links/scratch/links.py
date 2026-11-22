"""Reads (never runs) the alpo.ge Lean tree: an index of every theorem/lemma/def with its namespace-qualified name, then a
breadth-first walk from a root through the names each declaration's text mentions. Usage:
  python3 -I links.py <tree src dir> <out json> <root> [depth]"""
import os, re, sys, json
src, out, root = sys.argv[1], sys.argv[2], sys.argv[3]
depth = int(sys.argv[4]) if len(sys.argv) > 4 else 6
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([^\s(:{\[]+)')
idx = {}
for dp, _, fs in os.walk(src):
    for f in fs:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        try:
            lines = open(p, encoding='utf-8', errors='replace').read().split('\n')
        except OSError:
            continue
        ns = []
        for i, l in enumerate(lines):
            m = re.match(r'^namespace\s+(\S+)', l)
            if m: ns.append(m.group(1)); continue
            m = re.match(r'^end\s+(\S+)', l)
            if m and ns and ns[-1] == m.group(1): ns.pop(); continue
            m = DECL.match(l)
            if m:
                n = m.group(2)
                full = n if n.startswith('_root_.') else '.'.join(ns + [n]) if ns else n
                full = full.replace('_root_.', '')
                j = i + 1
                while j < len(lines) and lines[j].strip() and not DECL.match(lines[j]) and j - i < 60:
                    j += 1
                idx.setdefault(full, (os.path.relpath(p, src), i + 1, m.group(1), '\n'.join(lines[i:j])))
short = {}
for k in idx:
    short.setdefault(k.split('.')[-1], []).append(k)
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_'.₀-₉]*")
def refs(name):
    text = idx[name][3]
    body = text.split(':=', 1)[1] if ':=' in text else text
    seen = []
    for t in ID.findall(text):
        cands = [t] if t in idx else [k for k in short.get(t.split('.')[-1], []) if k.endswith(t)]
        for c in cands[:1]:
            if c != name and c not in seen: seen.append(c)
    return seen
walk, frontier, done = [], [root], set()
for d in range(depth):
    nxt = []
    for n in frontier:
        if n in done or n not in idx: continue
        done.add(n)
        f, line, kind, text = idx[n]
        r = refs(n)
        walk.append(dict(depth=d, name=n, kind=kind, file=f, line=line, head=text.split('\n')[0][:300], refs=r[:25]))
        nxt += [x for x in r if idx[x][2] in ('theorem', 'lemma')]
    frontier = nxt
json.dump(dict(n_decls=len(idx), walk=walk), open(out, 'w'), indent=1)
print(len(idx), 'declarations indexed;', len(walk), 'declarations walked from', root)
