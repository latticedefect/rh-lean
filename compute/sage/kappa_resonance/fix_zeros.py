import json, mpmath as mp, time
mp.mp.dps = 25
Z = json.load(open('data/zeros_gate.json'))
t0 = time.time()
hi = [str(mp.zetazero(k).imag) for k in range(1, 401)]
print('mp zetazero 400 in %.1fs; lcalc z1 %s vs mp %s; z400 lcalc %s mp %s' % (time.time() - t0, Z['zeta'][0], hi[0], Z['zeta'][399], hi[399]))
Z['zeta'][:400] = hi
Z['note'] = 'zeta: first 400 from mpmath zetazero (lcalc low zeros err ~5e-10), rest lcalc'
json.dump(Z, open('data/zeros_gate.json', 'w'))
