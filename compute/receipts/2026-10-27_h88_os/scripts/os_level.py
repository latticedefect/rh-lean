# os_level.py p [X] [supports]: the OS test (i), the termwise blocks (ii) and the controls (iii) at one level.
# supports: comma list of tags among f8,f4,f2 (a = log46/8, /4, /2), own2, own4 (a = log N/2, /4). Default f8,f4,f2,own2.
# Writes os_<p>.json and prints a log line per (support, span).
import sys, json, math, time, os
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oscore import *
p = int(sys.argv[1]); X = float(sys.argv[2]) if len(sys.argv) > 2 else 2.5
tags = sys.argv[3].split(',') if len(sys.argv) > 3 else ['f8', 'f4', 'f2', 'own2']
OUT = os.environ.get('OS_OUT', '.')
N = p // 108
SUP = {'f8': math.log(46) / 8, 'f4': math.log(46) / 4, 'f2': math.log(46) / 2, 'own2': math.log(N) / 2, 'own4': math.log(N) / 4}
t0 = time.time()
S, D = rows(p)
N1, lr, r = series_from_row(D)
Dh = D.copy(); Dh[len(D) // 2:] = 0; _, lrh, rh = series_from_row(Dh)
print("p=%d N=%d N1=%d NMAX=%d X=%g rows loaded %.1fs" % (p, N, N1, len(D) - 1, X, time.time() - t0))
out = dict(p=p, N=N, N1=N1, NMAX=len(D) - 1, X=X, res={})
COND = {}
def ev_tol(Q, Qh, G, idx, floor):
    ev = geneig(Q, G, idx); evh = geneig(Qh, G, idx)
    tol = np.maximum(10 * np.abs(ev - evh), max(10 * floor * COND['c'], 1e-13 * COND['c'] * np.max(np.abs(ev))))
    return ev, evh, tol
def summ(ev, tol=None):
    if tol is None: tol = max(1e-12, 1e-14 * COND['c']) * max(np.max(np.abs(ev)), 1e-300)
    i = inertia(ev, tol)
    return dict(inertia=i, lmin=float(ev[0]), lmax=float(ev[-1]), ev=[float(x) for x in ev])
for tag in tags:
    a = SUP[tag]
    if tag == 'own2' and abs(a - SUP['f2']) < 1e-12 and 'f2' in tags: continue
    sp = OSSpan(a); P = pieces(sp, p)
    cS, cterms = comb_S(sp, S, per_n=True)
    loc_coef = math.log(p / 108) - math.log(N1)
    base = P['arch108'] + loc_coef * P['A0'] + P['Gamma'] - cS
    line = ghat_line(sp, X)
    I, info = I_X(sp, lr, r, X, line=line); Ih, _ = I_X(sp, lrh, rh, X, line=line)
    QX = base - I; QXh = base - Ih
    Qeta = P['arch108'] - P['comb_eta2']
    G1 = sp.A0[:M, :M]
    R = dict(a=a, tau_max=info['tau_max'], nterms=info['nterms'], floor_os=info['floor_os'], floor_all=info['floor_all'],
             theta_defect_Qeta=theta_defect(Qeta), theta_defect_QX=theta_defect(QX),
             A0_os_norm=float(np.max(np.abs(os_block(P['A0'])))), arch_minus_archK_os=float(np.max(np.abs(os_block(P['arch108'] - P['archK'])))))
    for spn, idx in OSSPANS.items():
        rr = {}
        COND['c'] = float(np.linalg.cond(G1[np.ix_(idx, idx)])); rr['gram_cond'] = COND['c']
        ev, evh, tol = ev_tol(os_block(QX), os_block(QXh), G1, idx, info['floor_os'])
        rr['QX_os'] = dict(summ(ev, tol), lmin_halfrow=float(evh[0]), lmax_halfrow=float(evh[-1]))
        for nm, fn in (('QX_osplus', os_plus), ('QX_osminus', os_minus)):
            ev2, evh2, tol2 = ev_tol(fn(QX), fn(QXh), G1, idx, info['floor_os'])
            rr[nm] = summ(ev2, tol2)
        ev3, evh3, tol3 = ev_tol(weil_block(QX), weil_block(QXh), G1, idx, info['floor_all'])
        rr['QX_weil'] = summ(ev3, tol3)
        rr['Qeta_os'] = summ(geneig(os_block(Qeta), G1, idx))
        rr['Qeta_weil'] = summ(geneig(weil_block(Qeta), G1, idx))
        # (ii) termwise OS blocks (C convention; sign as the term enters Q^(X))
        terms = {'local(A0 terms)': loc_coef * P['A0'] + P['arch108'] - P['archK'], 'arch(K part)': P['archK'], 'Gamma': P['Gamma'],
                 '-comb_S': -cS, '-I_X(dual)': -I, '-comb_eta(Q_eta)': -P['comb_eta2']}
        tw = {}
        for nm, T in terms.items():
            B = os_block(T)
            evt = geneig(B, G1, idx)
            ep = geneig(os_plus(T), G1, idx); em = geneig(os_minus(T), G1, idx)
            tw[nm] = dict(summ(evt), norm=float(np.max(np.abs(evt))), osplus_norm=float(np.max(np.abs(ep))), osminus_norm=float(np.max(np.abs(em))),
                          osplus_inertia=summ(ep)['inertia'], osminus_inertia=summ(em)['inertia'])
        per = {}
        for n in sorted(cterms)[:8]:
            c, T = cterms[n]; evt = geneig(os_block(-T), G1, idx)
            per[str(n)] = dict(c_S=c, **summ(evt))
        tw['-comb_S per n (first 8)'] = per
        rr['termwise'] = tw
        # (iii) controls (kernels, both sides, as t-terms)
        tg, wg = gl(600, 0.0, 2 * a)
        ctl = {}
        for nm, ker in (('free m=1/2', lambda t: np.exp(-t / 2)), ('free m=1', lambda t: np.exp(-t)),
                        ('Gaussian sigma=a/2', lambda t: np.exp(-t ** 2 / (2 * (a / 2) ** 2)))):
            Mc = np.zeros((NF, NF))
            for ti, wi in zip(tg, wg): Mc += wi * ker(ti) * sp.corr_sym(ti)
            Mc = tterm(Mc) + tterm(sp.A0) * 0.5 * 0   # local part irrelevant to OS
            ctl[nm] = dict(os=summ(geneig(os_block(Mc), G1, idx)))
        # Toeplitz (Weil-type) block of the Gaussian kernel including its t = 0 mass: int_{-2a}^{2a} e^{-t^2/2s^2} A(t) dt
        Mg = np.zeros((NF, NF))
        for ti, wi in zip(tg, wg): Mg += wi * np.exp(-ti ** 2 / (2 * (a / 2) ** 2)) * 2 * sp.corr_sym(ti)
        ctl['Gaussian sigma=a/2']['weil'] = summ(geneig(weil_block(tterm(Mg)), G1, idx))
        ctl['shift delta(t-a)'] = dict(os=summ(geneig(os_block(tterm(2 * sp.corr_sym(a))), G1, idx)))
        ctl['+K (flipped arch)'] = dict(os=summ(geneig(os_block(-P['archK']), G1, idx)))
        rr['controls'] = ctl
        R[spn] = rr
        q = rr['QX_os']; e = rr['Qeta_os']; w = rr['QX_weil']
        print("p=%5d %-4s a=%.4f %-5s | Q^(%g)_OS inertia %s lmin %.4g lmax %.4g (half row %.4g) | OS+ %s OS- %s | Q_eta_OS %s lmin %.4g | Weil QX %s lmin %.4g | arch %s Gamma %s comb %s dual %s | %.0fs"
              % (p, tag, a, spn, X, q['inertia'], q['lmin'], q['lmax'], q['lmin_halfrow'], rr['QX_osplus']['inertia'], rr['QX_osminus']['inertia'],
                 e['inertia'], e['lmin'], w['inertia'], w['lmin'], tw['arch(K part)']['inertia'], tw['Gamma']['inertia'], tw['-comb_S']['inertia'],
                 tw['-I_X(dual)']['inertia'], time.time() - t0))
    out['res'][tag] = R
    json.dump(out, open(os.path.join(OUT, "os_%d.json" % p), "w"), indent=1)
print("done %.0fs" % (time.time() - t0))
