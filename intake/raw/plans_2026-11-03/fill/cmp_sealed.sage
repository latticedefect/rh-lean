import json, re
d = {r['q']: r for r in json.load(open('m8_levels.json'))}
def parse(fn, name):
    s = open(fn).read()
    m = re.search(r'def ' + name + r' : Matrix \(Fin \d+\) \(Fin \d+\) ℤ := !!\[(.*?)\]\n', s, re.S)
    rows = [[int(x) for x in row.replace('\n',' ').split(',')] for row in m.group(1).split(';')]
    return rows
def parsevec(fn, name):
    s = open(fn).read()
    m = re.search(r'def ' + name + r' : Fin \d+ → ℤ := !\[(.*?)\]', s, re.S)
    return [int(x) for x in m.group(1).split(',')]
base = '../../../../Definitions/'
for q, fn, nm, mn in [(167, base+'Def_RH_Thesis_Ramanujan167.lean', 'brandt167', 'mass167'),
                      (83, base+'Def_RH_Thesis_Cert83.lean', 'brandt', 'mass'),
                      (41, base+'Def_RH_Thesis_Cert41.lean', 'brandt', 'mass')]:
    Bs = parse(fn, nm); ms = parsevec(fn, mn)
    n = len(Bs)
    # coloured digraph isomorphism: mass as vertex colour
    def G(B, m):
        g = DiGraph({i: {j: B[i][j] for j in range(n) if B[i][j]} for i in range(n)}, weighted=True, loops=True)
        return g, [[i for i in range(n) if m[i] == c] for c in sorted(set(m))]
    g1, p1 = G(Bs, ms); g2, p2 = G(d[q]['B'], d[q]['mass'])
    print(q, n, d[q]['n'], 'iso:', g1.is_isomorphic(g2, edge_labels=True), 'masses multiset equal:', sorted(ms) == sorted(d[q]['mass']),
          'charpoly equal:', matrix(ZZ, Bs).charpoly() == matrix(ZZ, d[q]['B']).charpoly())
