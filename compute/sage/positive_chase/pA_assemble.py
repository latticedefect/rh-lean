# pA_assemble.py -- (A): Q_level (binned arb, exp_link5 / dual_remainder forms) and comb_I5 (binned arb, same script and binning
# with only the I5 dual terms, this run) -> Q_corr = Q_level + comb_I5; Res = Q_corr - Q_lim40 (Q_lim40 = Q_eta + Z_strip - Z_eta(<=H)).
# Error bar per eigenvalue: its shift between the two finest binnings. Usage: sage -python pA_assemble.py
import json, math, os, sys, numpy as np
from pcore import Span, zero_form, strip_and_eta, SPANS, gen_eig, sub
L5 = "../exp_link5/"; DR = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-25_dual_remainder/forms_5003_19.json"
JOBS = [(5003, 'L/8', L5 + "forms_5003_17_frac0.25.json", "forms_i5_5003_17_frac0.25.json"),
        (5003, 'L/4', L5 + "forms_5003_18_frac0.5.json", "forms_i5_5003_18_frac0.5.json"),
        (5003, 'L/2', DR, "forms_i5_5003_19_frac1.json"),
        (20021, 'L/8', L5 + "forms_20021_17_frac0.18335155326464989.json", "forms_i5_20021_17_frac0.18335155326464989.json"),
        (20021, 'L/4', L5 + "forms_20021_18_frac0.36670310652929977.json", "forms_i5_20021_18_frac0.36670310652929977.json"),
        (20021, 'L/2', L5 + "forms_20021_18_frac0.7334062130585995.json", "forms_i5_20021_18_frac0.7334062130585995.json"),
        (50021, 'L/8', L5 + "forms_50021_17_frac0.155947037182932.json", "forms_i5_50021_17_frac0.155947037182932.json"),
        (50021, 'L/4', L5 + "forms_50021_18_frac0.311894074365864.json", "forms_i5_50021_18_frac0.311894074365864.json"),
        (50021, 'L/2', L5 + "forms_50021_18_frac0.623788148731728.json", "forms_i5_50021_18_frac0.623788148731728.json")]
if len(sys.argv) > 1: JOBS = [j for j in JOBS if os.path.exists(j[3])]
def mat(d, key, mp=False):
    M = np.zeros((22, 22), dtype=object if mp else float)
    for kl, e in d['mats'].items():
        k, l = map(int, kl.split(','))
        v = e[key]; M[k, l] = M[l, k] = v if mp else float(v)
    return M
def inert(ev, err):
    tol = np.maximum(10 * err, 1e-12 * np.max(np.abs(ev)))
    return (int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol)))
out = {}
for (p, tag, ffull, fi5) in JOBS:
    if not os.path.exists(fi5): print("missing", fi5); continue
    F = json.load(open(ffull)); I = json.load(open(fi5))
    assert F['mlevels'] == I['mlevels'] and F['MF2'] == I['MF2'] and F['L'][:30] == I['L'][:30], (F['mlevels'], I['mlevels'])
    a = float(F['L']) / 2
    A0 = mat(F, 'A0'); Ga = mat(F, 'Gamma'); ar = mat(F, 'arch108'); ce = mat(F, 'comb_eta1')
    N1 = F['N0']; assert I['N0'] == N1
    base = ar + math.log(p / 108) * A0 + Ga - ce - math.log(N1) * A0
    Qeta = ar - 2 * ce
    sp = Span(a); strip, Leta = strip_and_eta(p); H = max(z[1] for z in strip)
    Zd = zero_form(sp, strip) - zero_form(sp, [(0.5, g, 1) for g in Leta if g <= H])
    Qlim = Qeta + Zd
    ms = F['mlevels'][-2:]
    for spn, idx in SPANS.items():
        A = sub(A0, idx); E = {}
        for m in ms:
            cD = mat(F, 'combD_%d' % m); cI = mat(I, 'combD_%d' % m)
            E[m] = dict(Qlevel=gen_eig(sub(base - cD, idx), A), Qcorr=gen_eig(sub(base - cD + cI, idx), A),
                        combI5=gen_eig(sub(-cI, idx), A), Res=gen_eig(sub(base - cD + cI - Qlim, idx), A),
                        resid_nonQeta=gen_eig(sub(base - cD + cI - Qeta, idx), A))
        e1, e0 = E[ms[1]], E[ms[0]]
        err = {k: np.abs(e1[k] - e0[k]) for k in e1}
        ql = gen_eig(sub(Qlim, idx), A); qe = gen_eig(sub(Qeta, idx), A)
        r = dict(p=p, a=a, tag=tag, span=spn, MF2=F['MF2'], mlevels=ms,
                 Qeta=dict(inertia=inert(qe, 0 * qe), lmin=float(qe[0])), Qlim40=dict(inertia=inert(ql, 0 * ql), lmin=float(ql[0]), norm=float(np.max(np.abs(ql)))))
        for k in ('Qlevel', 'Qcorr', 'combI5', 'Res', 'resid_nonQeta'):
            ev = e1[k]; er = err[k]
            r[k] = dict(inertia=inert(ev, er), lmin=float(ev[0]), lmax=float(ev[-1]), norm=float(np.max(np.abs(ev))),
                        neg=[float(x) for x in ev[ev < -np.maximum(10 * er, 1e-12 * np.max(np.abs(ev)))]][:6],
                        neg_err=[float(er[i]) for i in range(len(ev)) if ev[i] < -np.maximum(10 * er[i], 1e-12 * np.max(np.abs(ev)))][:6],
                        smallest_abs=[float(x) for x in ev[np.argsort(np.abs(ev))[:3]]])
        out['%d %s %s' % (p, tag, spn)] = r
        print("p=%5d %s %-6s | Q_level %s lmin %.4g | comb_I5 norm %.3g | Q_corr %s lmin %.4g (neg %s +- %s) | Res norm %.3g | Q_lim40 %s lmin %.3g | Q_eta lmin %.3g"
              % (p, tag, spn, r['Qlevel']['inertia'], r['Qlevel']['lmin'], r['combI5']['norm'], r['Qcorr']['inertia'], r['Qcorr']['lmin'],
                 ['%.4g' % x for x in r['Qcorr']['neg']], ['%.1g' % x for x in r['Qcorr']['neg_err']], r['Res']['norm'], r['Qlim40']['inertia'], r['Qlim40']['lmin'], r['Qeta']['lmin']), flush=True)
json.dump(out, open("pA_assemble.json", "w"), indent=1)
