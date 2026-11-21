# Quick test: the import closure (cone) of a module of the outside tree, read from the text of its imports.
# Usage: python3 -I cone.py <src root> <Module.Name> [<Module.Name> ...]  Prints the cone size and its top-level areas.
import os, re, sys, collections
root = sys.argv[1]
imp = re.compile(r'^\s*import\s+(\S+)', re.M)
def path(m): return os.path.join(root, *m.split('.')) + '.lean'
seen, todo, ext = set(), list(sys.argv[2:]), set()
while todo:
    m = todo.pop()
    if m in seen: continue
    p = path(m)
    if not os.path.exists(p): ext.add(m.split('.')[0]); continue
    seen.add(m)
    with open(p, encoding='utf-8') as f: txt = f.read()
    for i in imp.findall(txt.split('/-')[0] if False else txt):
        if i not in seen: todo.append(i)
areas = collections.Counter('.'.join(m.split('.')[:2]) for m in seen)
print('modules in cone:', len(seen)); print('outside packages:', sorted(ext))
for a, c in areas.most_common(25): print(f'{c:6d} {a}')
