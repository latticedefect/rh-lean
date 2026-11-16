"""blowup_reader post hoc (written after run 1): read beta with the exact Ei instead of Ei(x) ~ e^x/x.
For each (zero, sigma) and each P: solve Ei((beta - sigma) log P) = h_P for beta (the diagonal term alone),
and fit beta jointly: h_P = Ei((beta - sigma) log P) + c over P = 1e5..1e8 (c absorbs the other zeros' slowly varying part).
Usage: sage -python br_posthoc.py <results.json> <out.json>"""
import sys, json, math
import mpmath as mp
import numpy as np
r = json.load(open(sys.argv[1])); PS = r['PS']; out = {}
def inv(h, sg, P):
    L = math.log(P)
    try: return float(mp.findroot(lambda b: mp.ei((b - sg) * L) - h, 0.5)) if h > 0 else None
    except Exception: return None
def joint(hs, sg):
    sel = [i for i, P in enumerate(PS) if P >= 1e5]
    def resid(b):
        A = np.array([[float(mp.ei((b - sg) * math.log(PS[i]))), 1.0] for i in sel]); y = np.array([hs[i] for i in sel])
        coef, *_ = np.linalg.lstsq(A, y, rcond=None); return float(np.sum((A @ coef - y) ** 2)), coef
    bs = np.linspace(sg + 0.02, 0.95, 932); vals = [resid(b)[0] for b in bs]; j = int(np.argmin(vals))
    return float(bs[j]), resid(bs[j])[1].tolist()
for key in ('H1', 'C2'):
    out[key] = []
    for e in r[key]:
        sg = e.get('sigma', 0.4); hs = e['h']
        out[key].append({'gamma': e['gamma'], 'sigma': sg, 'beta_inv_by_P': [inv(h, sg, P) for h, P in zip(hs, PS)],
                         'beta_joint': joint(hs, sg)[0]})
e = r['C3']; out['C3'] = {'beta_inv_by_P': [inv(h, 0.4, P) for h, P in zip(e['h_fake'], PS)], 'beta_joint': joint(e['h_fake'], 0.4)[0]}
json.dump(out, open(sys.argv[2], 'w'), indent=1)
for key in ('H1', 'C2'):
    for x in out[key]: print(key, round(x['gamma'], 4), x['sigma'], 'beta_inv@1e8', x['beta_inv_by_P'][-1] and round(x['beta_inv_by_P'][-1], 4), 'joint', round(x['beta_joint'], 4))
print('C3', out['C3']['beta_inv_by_P'][-1], 'joint', out['C3']['beta_joint'])
