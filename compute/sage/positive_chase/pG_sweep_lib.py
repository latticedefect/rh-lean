# pG_sweep.py -- (B)/(C) at the registered small abscissae X = 2.5, 3 (needs the extended rows: class levels to 200000, 5003 to
# 410000 (exp_link5), 20021 to 150000 (ext20021/), 50021 to 600000 (ext50021/), both built here and gated against the cache): Q^(X) on the own-L spans a = L/2, L/4 and,
# for 5003/20021/50021, the fixed spans log46/{2,4}. Tail check: the same form with the row cut at half its length.
# Usage: sage -python pG_sweep.py p1,p2,...
import sys, json, math, os, numpy as np
sys.stdout.reconfigure(line_buffering=True)
import pcore
from pcore import *
def rows(p):
    if p == 5003:
        Z = np.load(os.path.join(HERE, "../exp_link5/rows_ext_5003_410000.npz")); S = Z["G11"].real.copy(); D = Z["D_r1"].real.copy()
    elif p == 20021 and os.path.exists(os.path.join(HERE, "ext20021/rows_20021.npz")):
        Z = np.load(os.path.join(HERE, "ext20021/rows_20021.npz")); S = Z["S"].copy(); D = Z["D"].copy()
    elif p == 50021 and os.path.exists(os.path.join(HERE, "ext50021/rows_50021.npz")):
        Z = np.load(os.path.join(HERE, "ext50021/rows_50021.npz")); S = Z["S"].copy(); D = Z["D"].copy()
    else:
        S, D = load_rows(p)
    S[0] = 0; D[0] = 0; return S, D
out = {}
for p in ([int(x) for x in sys.argv[1].split(',')] if __name__ == '__main__' else []):
    S, D = rows(p); N = p // 108
    sup = {'own L/2': math.log(N) / 2, 'own L/4': math.log(N) / 4}
    for tag, a in sup.items():
        lf = LevelForms(p, a, S, D)
        Dh = D.copy(); Dh[len(D) // 2:] = 0; N1h, lrh, rh = series_from_row(Dh)
        for X in (2.5, 3.0):
            QX, info = lf.QX(X); QXh, _ = lf.QX(X, lrh, rh)
            for spn in ('cos', 'thesis'):
                ev = eig_span(QX, lf.A0, spn); evh = eig_span(QXh, lf.A0, spn); err = np.abs(ev - evh)
                tol = np.maximum(10 * err, max(10 * info['floor'], 1e-13 * np.max(np.abs(ev))))
                qe = eig_span(lf.Qeta, lf.A0, spn)
                r = dict(p=p, m0=108 * (N + 1) - p, a=a, X=X, span=spn, NMAX=len(D) - 1, kappa=int(np.sum(ev < -tol)), unresolved=int(np.sum(np.abs(ev) <= tol)),
                         lmin=float(ev[0]), lmin_halfrow=float(evh[0]), Qeta_lmin=float(qe[0]), floor=info['floor'])
                out['%d|%s|%g|%s' % (p, tag, X, spn)] = r
                print("p=%5d m0=%3d %s a=%.4f X=%.1f %-6s | Q^(X) kappa %d (unres %d) lmin %.5g (half row %.5g) | Q_eta lmin %.5g | NMAX %d"
                      % (p, r['m0'], tag, a, X, spn, r['kappa'], r['unresolved'], r['lmin'], r['lmin_halfrow'], r['Qeta_lmin'], r['NMAX']))
    if __name__ == '__main__': json.dump(out, open("pG_sweep_%s.json" % sys.argv[1].replace(',', '_'), "w"), indent=1)
