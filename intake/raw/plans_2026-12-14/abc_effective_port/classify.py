import os, hashlib, sys
RH = '/Users/tomblackburn/Developer/rh-lean'
SRC = '/private/tmp/claude-501/s/824713970963/scratchpad/dl-openai-math-d8a83e9/repo/lean'
PORT = os.path.join(RH, 'Ports/OpenaiErh')
man = {}
for mf, strip in [('intake/raw/plans_2026-12-12/openai_erh/port/MANIFEST.sha256', 'src/'),
                  ('intake/raw/plans_2026-12-14/abc_port/MANIFEST.sha256', ''),
                  ('intake/raw/plans_2026-12-14/beal_port/MANIFEST.sha256', '')]:
    for l in open(os.path.join(RH, mf)):
        h, p = l.split(None, 1); p = p.strip()
        if strip and p.startswith(strip): p = p[len(strip):]
        man.setdefault(p, []).append((h, mf.split('/')[-2] if 'port' != mf.split('/')[-2] else 'erh'))
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
cone = [l.strip() for l in open(sys.argv[1])]
new, same, differ, nomanifest = [], [], [], []
for f in cone:
    up = sha(os.path.join(SRC, f))
    pp = os.path.join(PORT, f)
    if not os.path.exists(pp):
        new.append(f); continue
    if f not in man:
        nomanifest.append(f); continue
    hs = man[f]
    if any(h == up for h, _ in hs): same.append(f)
    else: differ.append((f, hs))
print('cone', len(cone), 'new', len(new), 'same-as-copied', len(same), 'differ', len(differ), 'in-port-no-manifest', len(nomanifest))
open('new_files.txt', 'w').write('\n'.join(new) + '\n')
open('differ_files.txt', 'w').write('\n'.join(f + '  ' + str(hs) for f, hs in differ) + '\n')
for f in nomanifest: print('NOMAN', f)
