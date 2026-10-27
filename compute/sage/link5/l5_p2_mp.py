# l5_p2_mp.py -- P2 binned Q_level spectra in mpmath (dps 110) from the 400-bit decimal strings of forms_<p>_*_frac*.json:
# generalised eigenvalues against A0, every binning; resolved = |lambda| > 10 x (max shift between consecutive binnings).
import json, glob, mpmath as mp
from l5core import SPANS
mp.mp.dps = 110
res = {}
for fn in sorted(glob.glob("forms_*_frac*.json")):
    F = json.load(open(fn)); p = F['p']; N0 = F['N0']; ml = F['mlevels']
    for spn, idx in SPANS.items():
        m = len(idx)
        def M(fun):
            X = mp.matrix(m, m)
            for i, k in enumerate(idx):
                for j, l in enumerate(idx):
                    e = F['mats']['%d,%d' % (min(k, l), max(k, l))]; X[i, j] = fun(e)
            return X
        A0 = M(lambda e: mp.mpf(e['A0']))
        Lc = mp.cholesky(A0); Li = mp.inverse(Lc)
        evs = []
        for b in ml:
            Q = M(lambda e: mp.mpf(e['arch108']) + mp.log(mp.mpf(p) / 108) * mp.mpf(e['A0']) + mp.mpf(e['Gamma']) - mp.mpf(e['comb_eta1'])
                  - mp.log(N0) * mp.mpf(e['A0']) - mp.mpf(e['combD_%d' % b]))
            X = Li * Q * Li.T; X = (X + X.T) / 2
            evs.append(sorted(mp.eigsy(X, eigvals_only=True)))
        sh = [max(abs(evs[-1][i] - evs[-2][i]), abs(evs[-2][i] - evs[-3][i])) for i in range(m)]
        fin = evs[-1]; resd = [abs(fin[i]) > 10 * sh[i] for i in range(m)]
        inert = (sum(1 for i in range(m) if resd[i] and fin[i] > 0), sum(1 for i in range(m) if not resd[i]), sum(1 for i in range(m) if resd[i] and fin[i] < 0))
        key = "%d a=%.4f %s" % (p, float(mp.mpf(F['L'])) / 2, spn)
        res[key] = dict(inertia=inert, ev=[mp.nstr(x, 8) for x in fin], shift=[mp.nstr(x, 2) for x in sh])
        print(key, "resolved inertia", inert)
        print("   ev   :", " ".join(mp.nstr(x, 6) for x in fin))
        print("   shift:", " ".join(mp.nstr(x, 2) for x in sh), flush=True)
json.dump(res, open("p2_binned_mp.json", "w"), indent=1)
