import json
print('| oc | N=46: DH (n-, min eig) | chi-4 | N=185: DH | chi-4 | N=463: DH | chi-4 |'); print('|---|---|---|---|---|---|---|')
D = {N: json.load(open('hf_scan_N%d.json' % N)) for N in (46, 185, 463)}
for oc in D[46]:
    cells = []
    for N in (46, 185, 463):
        for f in ('DH', 'chi-4'):
            r = D[N][oc][f]; i = r['inertia_W'] or r['inertia_Q']
            cells.append('%d, %.3g' % (i[2], r['low3'][0]))
    print('| %.2f | %s |' % (float(oc), ' | '.join(cells)))
