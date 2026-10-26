# zeros for the explicit-formula gate: zeta (lcalc), L(eta) = zeta_{Q(2^(1/3))}/zeta (PARI lfunzeros)
import json, time
t0 = time.time()
z = lcalc.zeros(2000)
print('zeta zeros', len(z), float(z[0]), float(z[-1]), '%.1fs' % (time.time()-t0), flush=True)
out = {'zeta': [str(x) for x in z]}
t0 = time.time()
try:
    L = pari('lfundiv(lfuncreate(x^3-2), lfuncreate(1))')
    Z = pari.lfunzeros(L, 400)
    out['eta'] = [str(x) for x in Z]
    print('eta zeros', len(Z), Z[0], Z[len(Z)-1], '%.1fs' % (time.time()-t0), flush=True)
    print('eta conductor/check', pari.lfunparams(L))
except Exception as e:
    print('eta failed', e)
json.dump(out, open('data/zeros_gate.json','w'))
