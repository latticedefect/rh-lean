import re, os, sys, collections
root = sys.argv[1]
names = set(re.findall(r'^\s+name:\s*(\S+)', open(os.path.join(root,'dag/nodes.yaml')).read(), re.M))
short = collections.defaultdict(list)
for n in names: short[n.split('.')[-1]].append(n)
rows = []; seen = collections.defaultdict(list)
skip = ('sphere_packing', '/packing', 'SpherePacking', '/upstream')
for d, _, fs in os.walk(os.path.join(root, 'intake/raw')):
    rel = os.path.relpath(d, root)
    if not (('/plans_2026-11' in '/'+rel) or 'scratch_2026' in rel): continue
    if any(s in rel for s in skip) or '.lake' in rel: continue
    for f in fs:
        if not f.endswith('.lean'): continue
        p = os.path.join(rel, f); src = open(os.path.join(root, p), errors='ignore').read()
        ns = re.findall(r'^namespace\s+(\S+)', src, re.M)
        for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma)\s+(\S+)', src, re.M):
            nm = m.group(2); body = src[m.end(): m.end()+4000]
            nxt = re.search(r'^(?:theorem|lemma|def|structure|end|namespace|section)\b', body, re.M)
            body = body[:nxt.start()] if nxt else body
            sor = 'sorry' in body
            last = nm.split('.')[-1]
            if any(n.endswith('.'+nm) or n == nm for n in names): st = 'IN_DAG'
            elif last in short: st = 'NAME_IN_DAG?'
            else: st = 'UNFILED'
            seen[last].append(p)
            rows.append((rel.split('/')[2], p, nm, 'sorry' if sor else 'proof', st))
dup = {k for k, v in seen.items() if len(set(v)) > 1}
out = open(os.path.join(root, 'dag/intake_inventory.tsv'), 'w')
out.write('folder\tfile\ttheorem\tbody\tdag\tsame_name_in_other_files\n')
for r in sorted(rows):
    out.write('\t'.join(r) + '\t' + ('yes' if r[2].split('.')[-1] in dup else '') + '\n')
c = collections.Counter((r[3], r[4]) for r in rows)
print(len(rows), 'theorems;', dict(c)); print('names repeated across files:', len(dup))
by = collections.Counter(r[0] for r in rows if r[4]=='UNFILED' and r[3]=='proof')
print('unfiled proved by folder:', by.most_common(12))
