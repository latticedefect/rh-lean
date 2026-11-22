"""Reads only the import lines of the alpo.ge tree (never runs it): the set of its own modules that a root transitively
imports, with file count and bytes. Usage: python3 -I cone.py <src dir> <root module> <out list>"""
import os, re, sys
src, root, out = sys.argv[1], sys.argv[2], sys.argv[3]
IMP = re.compile(r'^\s*import\s+(\S+)')
def path(m): return os.path.join(src, *m.split('.')) + '.lean'
seen, todo, ext = set(), [root], set()
while todo:
    m = todo.pop()
    if m in seen: continue
    p = path(m)
    if not os.path.exists(p):
        ext.add(m.split('.')[0]); continue
    seen.add(m)
    with open(p, encoding='utf-8', errors='replace') as f:
        for l in f:
            s = l.strip()
            if not s or s.startswith('--'): continue
            mm = IMP.match(l)
            if mm: todo.append(mm.group(1)); continue
            if s.startswith('/-') or s.startswith('module') or s.startswith('prelude'): continue
            break
size = sum(os.path.getsize(path(m)) for m in seen)
open(out, 'w').write('\n'.join(sorted(seen)) + '\n')
print(f"{root}: {len(seen)} modules of the tree, {size / 1e6:.0f} MB of source; external roots: {sorted(ext)}")
