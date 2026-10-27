# pB_assemble.py -- (B): per class level (own L = log N, a = L/2 (frac 1), L/4 (frac 0.5)): Q_level and Q_corr = Q_level + comb_I5 from
# the binned arb runs (dr_forms_lv.py; error bar = shift between the two finest binnings), Q_eta, and the prime-side Q^(X) (X = 3.5, 5)
# from pcore. Writes pB_assemble.json. Usage: sage -python pB_assemble.py p1,p2,...
import sys, json, math, os, numpy as np
sys.stdout.reconfigure(line_buffering=True)
from pcore import *
def mat(d, key):
    M = np.zeros((22, 22))
    for kl, e in d['mats'].items():
        k, l = map(int, kl.split(',')); M[k, l] = M[l, k] = float(e[key])
    return M
def inert(ev, err):
    tol = np.maximum(10 * err, 1e-12 * np.max(np.abs(ev)))
    return (int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol)))
ps = [int(x) for x in sys.argv[1].split(',')]
out = json.load(open("pB_assemble.json")) if os.path.exists("pB_assemble.json") else {}
for p in ps:
    S, D = load_rows(p); N = p // 108; N0 = N + 1; m0 = 108 * N0 - p
    for fr in ('1', '0.5'):
        ff = "forms_%d_15_frac%s.json" % (p, fr); fi = "forms_i5_%d_15_frac%s.json" % (p, fr)
        if not (os.path.exists(ff) and os.path.exists(fi)): print("missing", p, fr); continue
        F = json.load(open(ff)); I = json.load(open(fi)); a = float(F['L']) / 2
        A0 = mat(F, 'A0'); base = mat(F, 'arch108') + math.log(p / 108) * A0 + mat(F, 'Gamma') - mat(F, 'comb_eta1') - math.log(F['N0']) * A0
        Qeta = mat(F, 'arch108') - 2 * mat(F, 'comb_eta1')
        ms = F['mlevels'][-2:]
        lf = LevelForms(p, a, S, D)
        QXs = {X: lf.QX(X) for X in (3.5, 5.0)}
        for spn, idx in SPANS.items():
            A = sub(A0, idx); E = {}
            for m in ms:
                cD = mat(F, 'combD_%d' % m); cI = mat(I, 'combD_%d' % m)
                E[m] = dict(Qlevel=gen_eig(sub(base - cD, idx), A), Qcorr=gen_eig(sub(base - cD + cI, idx), A), combD=gen_eig(sub(cD, idx), A))
            r = dict(p=p, m0=m0, p_mod_108=p % 108, N0=N0, N1=F['N0'], a=a, frac=fr, span=spn)
            for k in E[ms[1]]:
                ev = E[ms[1]][k]; er = np.abs(ev - E[ms[0]][k])
                r[k] = dict(inertia=inert(ev, er), lmin=float(ev[0]), maxerr=float(er.max()), norm=float(np.max(np.abs(ev))))
            qe = gen_eig(sub(Qeta, idx), A); r['Qeta'] = dict(inertia=inertia(qe, 1e-13 * max(abs(qe))), lmin=float(qe[0]))
            for X, (QX, info) in QXs.items():
                ev = eig_span(QX, lf.A0, spn); tol = max(10 * info['floor'], 1e-13 * np.max(np.abs(ev)))
                r['QX%g' % X] = dict(inertia=inertia(ev, tol), lmin=float(ev[0]), floor=info['floor'])
            # consistency: binned Q_eta pieces vs pcore
            r['dQeta_pcore'] = float(np.max(np.abs(sub(Qeta - lf.Qeta, idx))))
            out['%d %s %s' % (p, fr, spn)] = r
            print("p=%5d m0=%3d a=%.3f %-6s | Q_level %s lmin %.4g (err %.1e) | Q_corr %s lmin %.4g (err %.1e) | Q^(3.5) %s lmin %.4g | Q^(5) %s lmin %.4g | Q_eta %s lmin %.4g | |comb_D| %.3g | dQeta %.1e"
                  % (p, m0, a, spn, r['Qlevel']['inertia'], r['Qlevel']['lmin'], r['Qlevel']['maxerr'], r['Qcorr']['inertia'], r['Qcorr']['lmin'], r['Qcorr']['maxerr'],
                     r['QX3.5']['inertia'], r['QX3.5']['lmin'], r['QX5']['inertia'], r['QX5']['lmin'], r['Qeta']['inertia'], r['Qeta']['lmin'], r['combD']['norm'], r['dQeta_pcore']))
    json.dump(out, open("pB_assemble.json", "w"), indent=1)
