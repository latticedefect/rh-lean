"""blowup_reader post hoc 2 (Tom: "go with the explicity formula wsa the loss of maring on small primes? it should converge highe"):
read zero k with every OTHER zero's explicit-formula term removed (the first 2000 zeros, held at beta = 1/2):
  h_P^(k) = h_P + Re sum_{j != k} [E1((s - rho_j) log P) + E1((s - conj rho_j) log P)],  then solve Ei((beta - sigma) log P) = h_P^(k)
  (minus the conjugate partner's own term, also on the line). Conditional on the other zeros being on the line.
Usage: sage -python br_posthoc2.py <results.json> <zeros.json> <out.json>"""
import sys, json, math
import numpy as np
import mpmath as mp
from scipy.special import exp1
r = json.load(open(sys.argv[1])); PS = r['PS']
G = np.array([float(g) for g in json.load(open(sys.argv[2]))['zeta']])
out = {'H1': []}
for e in r['H1']:
    sg, g = e['sigma'], e['gamma']; k = int(np.argmin(abs(G - g))); s = complex(sg, g)
    rows = []
    for h, P in zip(e['h'], PS):
        L = math.log(P)
        others = np.delete(G, k)
        z = np.concatenate([(s - (0.5 + 1j * others)) * L, (s - (0.5 - 1j * G)) * L])
        corr = float(np.sum(exp1(z).real))
        hk = h + corr
        try: b = float(mp.findroot(lambda bb: mp.ei((bb - sg) * L) - hk, 0.5)) if hk > 0 else None
        except Exception: b = None
        rows.append(b)
    out['H1'].append({'gamma': g, 'sigma': sg, 'beta_by_P': rows})
    print(round(g, 2), sg, ['%.5f' % b if b else '   -   ' for b in rows], flush=True)
json.dump(out, open(sys.argv[3], 'w'), indent=1)
