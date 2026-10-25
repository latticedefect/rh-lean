import re, os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'deps.py')).read().split("target = sys.argv[1]")[0])
cl = closure('OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional')
groups = {
 'l_y=23/48':      r'(?<![\d])23 ?/ ?48(?!\d)',
 'M=5/6 (row/XY)': r'5 ?/ ?6 ?- ?2 ?\* ?d|\^ ?\(5 ?/ ?6 ?: ?ℝ\)|Z\^\(5/6',
 'C=3/16':         r'(?<![\d])3 ?/ ?16(?!\d)',
 'b=1/8':          r'(?<![\d])1 ?/ ?8(?![\d])',
 'theta=7/8':      r'(?<![\d])7 ?/ ?8(?![\d])',
 'C0=-1/48':       r'(?<![\d])1 ?/ ?48(?!\d)',
 'margins':        r'49/440640|63/800|79/800|7/1200|529/2400|49/14400|23/960|53/32|17/48000|5 ?/ ?16(?!\d)',
}
per = {}
for m in sorted(cl):
    txt = open(path(m)).read()
    h = {g: len(re.findall(p, txt)) for g, p in groups.items()}
    if any(h.values()): per[m] = h
tot = {g: sum(h[g] for h in per.values()) for g in groups}
nf = {g: sum(1 for h in per.values() if h[g]) for g in groups}
print('files touched:', len(per))
for g in groups: print('  %-16s %4d hits in %3d files' % (g, tot[g], nf[g]))
core = [m for m, h in per.items() if h['l_y=23/48'] or h['M=5/6 (row/XY)'] or h['C=3/16']]
print('files with l_y / M / C(theta) (must change):', len(core))
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'censusC.txt'), 'w') as f:
    for m, h in sorted(per.items(), key=lambda kv: -sum(kv[1].values())):
        f.write('%-75s %s\n' % (m.replace('OAI.NumberTheory.DirichletL.', ''), ' '.join('%s=%d' % (g.split('=')[0], v) for g, v in h.items() if v)))
