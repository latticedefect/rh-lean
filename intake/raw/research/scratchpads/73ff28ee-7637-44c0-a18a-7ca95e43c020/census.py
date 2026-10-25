import re, os, sys
sys.path.insert(0, os.path.dirname(__file__))
exec(open(os.path.join(os.path.dirname(__file__), 'deps.py')).read().split("target = sys.argv[1]")[0])
cl = closure('OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional')
pat = re.compile(r'(?<![\d.])(17 ?/ ?48|23 ?/ ?48|13 ?/ ?16|11 ?/ ?16|3 ?/ ?16|1 ?/ ?48|7 ?/ ?8|5 ?/ ?6|1 ?/ ?6|1 ?/ ?8|39 ?/ ?48|5 ?/ ?16|8 ?/ ?39|53 ?/ ?32|23 ?/ ?960|13 ?/ ?9600|79 ?/ ?800|63 ?/ ?800|51 ?/ ?64|49 ?/ ?440640|7 ?/ ?1200|529 ?/ ?2400|49 ?/ ?14400|17 ?/ ?96|13 ?/ ?96|25 ?/ ?96)(?![\d])')
tot_lines = 0; files = []
for m in sorted(cl):
    p = path(m); hits = []
    for i, l in enumerate(open(p)):
        if l.lstrip().startswith('--') or l.lstrip().startswith('import'): continue
        f = pat.findall(l)
        if f: hits.append((i+1, f))
    if hits:
        files.append((m, hits)); tot_lines += len(hits)
print('files', len(files), 'hit lines', tot_lines)
from collections import Counter
c = Counter(x for _, h in files for _, fs in h for x in fs)
print(c.most_common())
with open(os.path.join(os.path.dirname(__file__), 'census.txt'), 'w') as out:
    for m, h in files:
        out.write('%s %d\n' % (m, len(h)))
