# pC.py -- (C) and (D): the left-truncated form Q^(X) = arch_p - comb_S - log N1 A0 - I_X[G_D] (all zeros of Lambda_S with
# Re s > 2 - X, every height, prime side) and its Brandt-free twin Q^(X)_I5 (G from the ideal-count series), against Q_lim40 and Q_eta.
# Usage: sage -python pC.py p frac1,frac2,... X1,X2,... [ext410]   (a = log(46)/2 * frac)
import sys, json, math, time, numpy as np
sys.stdout.reconfigure(line_buffering=True)
import pcore
from pcore import *
p = int(sys.argv[1]); fracs = [float(x) for x in sys.argv[2].split(',')]; Xs = [float(x) for x in sys.argv[3].split(',')]
if len(sys.argv) > 4 and sys.argv[4] == 'ext410':
    pcore.EXT5003 = pcore.os.path.join(pcore.HERE, "../exp_link5/rows_ext_5003_410000.npz")
T0 = time.time()
S, D = load_rows(p)
N1, lrI, rI = series_from_row(D, p, i5=True)
strip, Leta = strip_and_eta(p); H = max(z[1] for z in strip)
res = {}
for fr in fracs:
    a = math.log(46) / 2 * fr
    lf = LevelForms(p, a, S, D)
    assert lf.N1 == N1
    Zd = zero_form(lf.sp, strip) - zero_form(lf.sp, [(0.5, g, 1) for g in Leta if g <= H])
    Qlim = lf.Qeta + Zd
    for X in Xs:
        QX, info = lf.QX(X)
        QXi, infoi = lf.QX(X, lrI, rI)
        for spn in ('cos', 'thesis'):
            r = {}
            for nm, Q, fl in (('QX', QX, info['floor']), ('QX_I5', QXi, infoi['floor']), ('Qlim40', Qlim, 0.0), ('Qeta', lf.Qeta, 0.0)):
                ev = eig_span(Q, lf.A0, spn); tol = max(10 * fl, 1e-13 * np.max(np.abs(ev)))
                r[nm] = dict(inertia=inertia(ev, tol), lmin=float(ev[0]), neg=[float(x) for x in ev if x < -tol][:5], tol=tol)
            r['info'] = {k: (float(v) if not isinstance(v, int) else v) for k, v in info.items()}
            r['row_end_term'] = float(abs(D[-1]) / abs(D[N1]) * (len(D) / N1) ** (-X))
            res['%g|%g|%s' % (fr, X, spn)] = r
            print("[%5.0fs] p=%d a=%.4f (frac %g) X=%g %-6s | Q^(X) %s lmin %.5g neg %s | Q^(X)_I5 %s lmin %.4g | Q_lim40 %s lmin %.4g | Q_eta lmin %.4g | floor %.1e nterms %d dropped %.1e rowend %.1e"
                  % (time.time() - T0, p, a, fr, X, spn, r['QX']['inertia'], r['QX']['lmin'], ['%.4g' % x for x in r['QX']['neg']], r['QX_I5']['inertia'], r['QX_I5']['lmin'],
                     r['Qlim40']['inertia'], r['Qlim40']['lmin'], r['Qeta']['lmin'], info['floor'], info['nterms'], info['dropped'], r['row_end_term']))
json.dump(res, open("pC_%d_%s_%s.json" % (p, sys.argv[2].replace(',', '_'), sys.argv[3].replace(',', '_')), "w"), indent=1)
