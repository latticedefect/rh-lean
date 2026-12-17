import os, re, sys, collections
REPO = '/Users/tomblackburn/Developer/rh-lean'
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([^\s:({\[]+)', re.M)
SKIP = {'.lake', '.git', 'oaimath', 'src_grh', 'p2mout', 'p2mout2', 'wire', 'node_modules'}
def walk(root):
    for d, ds, fs in os.walk(root):
        ds[:] = [x for x in ds if x not in SKIP]
        for f in fs:
            if f.endswith('.lean'):
                yield os.path.join(d, f)
repo_names = set()
for p in walk(REPO):
    try:
        t = open(p, encoding='utf-8', errors='ignore').read()
    except Exception:
        continue
    for m in DECL.finditer(t):
        repo_names.add(m.group(2).split('.')[-1])
print('repo declarations:', len(repo_names), file=sys.stderr)
base = '/private/tmp/claude-501/s'
rows = []
for s in sorted(os.listdir(base)):
    sp = os.path.join(base, s, 'scratchpad')
    if not os.path.isdir(sp):
        continue
    for p in walk(sp):
        t = open(p, encoding='utf-8', errors='ignore').read()
        names = [m.group(2).split('.')[-1] for m in DECL.finditer(t)]
        names = [n for n in names if n not in ('_', 'inst')]
        miss = [n for n in names if n not in repo_names]
        rows.append((p, len(t.splitlines()), len(names), miss, 'sorry' in t))
miss_rows = [r for r in rows if r[3]]
print(f'scanned {len(rows)} .lean files; {len(miss_rows)} declare names not found in the repo')
for p, nl, nd, miss, so in sorted(miss_rows, key=lambda r: -len(r[3])):
    print(f'{len(miss):4d}/{nd:<4d} lines={nl:<6d} sorry={so!s:5} {p}  e.g. {", ".join(miss[:4])}')
