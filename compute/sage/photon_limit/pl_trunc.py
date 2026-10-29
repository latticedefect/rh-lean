# pl_trunc.py OUT.json : the fallback "truncation -> limit": Q_K^(X) = arch3 + P - 2 sum_{n <= X} Lambda_K(n) n^{-1/2} A(log n)
# (the photon target's own prime side cut at X), X = 1 ... e^{2a}; positivity (full span and v-perp) and distance to Q_K.
# For |w| < a the prime side stops at n < e^{2a}, so Q_K^(X) = Q_K exactly for X >= e^{2a}. Run with sage -python.
import sys, json, math
import numpy as np
from pl_core import Target, A46, eig, SPANS, sub

OUT = sys.argv[1]; res = {}
for k, a in A46.items():
    T = Target(a); sp = T.sp; L = 2 * a; M = int(math.exp(L)) + 1
    Q = T.arch3 + T.P; rows = []
    for X in range(1, M + 1):
        if X >= 2 and T.cK[X] != 0.0 and math.log(X) < L:
            Q = Q - 2 * T.cK[X] / math.sqrt(X) * sp.corr(math.log(X))
        if X == 1 or (X >= 2 and T.cK[X] != 0.0) or X == M:
            r = dict(X=X)
            for spn in ('cos', 'thesis'):
                idx = SPANS[spn]
                r[spn] = dict(min=float(eig(Q, T.A0, spn)[0]), min_vperp=float(eig(Q, T.A0, spn, T.v)[0]),
                              rel_QK=float(np.linalg.norm(sub(Q - T.QK, idx), 2) / np.linalg.norm(sub(T.QK, idx), 2)))
            rows.append(r)
            print("%s X=%3d  cos min %.4g v-perp %.4g rel %.3g | thesis min %.4g v-perp %.4g rel %.3g" % (
                k, X, r['cos']['min'], r['cos']['min_vperp'], r['cos']['rel_QK'], r['thesis']['min'], r['thesis']['min_vperp'], r['thesis']['rel_QK']), flush=True)
    res[k] = rows
json.dump(res, open(OUT, "w"), indent=1)
