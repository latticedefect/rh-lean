# dr_analyse.py -- spectra, inertia, mirror overlaps for Q_eta, Q_level, R_level (proposal.md) from forms_<p>_<MF>.json.
# Usage: sage -python dr_analyse.py forms_<p>_<MF>.json [zeroside_ext.json ...] ; mpmath dps 50. Writes summary_<p>.json
import sys, json, math, os
import mpmath as mp
mp.mp.dps = 50
F = json.load(open(sys.argv[1])); EXT = [json.load(open(f)) for f in sys.argv[2:]]
p, N, N0 = F['p'], F['N'], F['N0']; L = mp.mpf(F['L'])
mlev = F['mlevels']; MSEL = mlev[-1]
lp = mp.mpf(F['log_p_108N0'])
MPW = "/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24/pontryagin_index/mp_window_%d.json" % N

def mat(sp, f, src=None):
    src = src or F['mats']; n = len(sp); X = mp.matrix(n, n)
    for a, k in enumerate(sp):
        for b, l in enumerate(sp):
            kk, ll = min(k, l), max(k, l); X[a, b] = f(src['%d,%d' % (kk, ll)])
    return X
M = lambda key: (lambda e: mp.mpf(e[key]))

def geig(Q, Nm):
    Lc = mp.cholesky(Nm); Li = mp.inverse(Lc)
    X = Li * Q * Li.T; X = (X + X.T) / 2
    E, V = mp.eigsy(X)
    idx = sorted(range(len(E)), key=lambda i: E[i])
    return [E[i] for i in idx], [Li.T * V[:, i] for i in idx]

msq = mp.sinh(L / 2) + L / 2       # ||cosh(w/2) 1_{|w|<L/2}||^2
def mirror(c, Nm, M0):
    nc = (c.T * Nm * c)[0]; cm = sum(c[i] * M0[i] for i in range(Nm.rows))
    proj = (M0.T * mp.inverse(Nm) * M0)[0]
    return abs(cm) / mp.sqrt(nc * msq), abs(cm) / mp.sqrt(nc * proj)
def inertia(ev, tol):
    return [sum(1 for x in ev if x > tol), sum(1 for x in ev if abs(x) <= tol), sum(1 for x in ev if x < -tol)]
s = lambda x, d=8: mp.nstr(x, d)

summary = dict(p=p, N=N, N0=N0, mlevels=mlev, spans={})
print("p=%d N=%d N0=%d L=%s; comb_D^rem binning levels 2^%s; log(p/108N0) = %s" % (p, N, N0, s(L, 10), mlev, s(lp, 6)))
mpw = json.load(open(MPW)) if os.path.exists(MPW) else None
for spn, sp in F['spans'].items():
    Nm = mat(sp, M('A0')); M0 = mp.matrix([mp.mpf(F['M0'][k]) for k in sp])
    Qeta = mat(sp, lambda e: mp.mpf(e['arch108']) - 2 * mp.mpf(e['comb_eta1']))
    Gam = mat(sp, M('Gamma')); ce1 = mat(sp, M('comb_eta1'))
    Rm = {m: Gam + lp * Nm + ce1 - mat(sp, M('combD_%d' % m)) for m in mlev}
    R = Rm[MSEL]; Ql = Qeta + R
    dR = geig(Rm[mlev[-1]] - Rm[mlev[-2]], Nm)[0]; binerr = max(abs(dR[0]), abs(dR[-1]))
    dR2 = geig(Rm[mlev[-2]] - Rm[mlev[-3]], Nm)[0]; binerr2 = max(abs(dR2[0]), abs(dR2[-1]))
    quad = max(max(abs(mp.mpf(F['mats'][k]['Gamma_err'])), abs(mp.mpf(F['mats'][k]['I108_err']))) for k in F['mats'])
    tolR = 10 * max(binerr, quad, mp.mpf(F['comb_eta_grid_dev']))
    tolQ = 10 * max(quad, mp.mpf(F['comb_eta_grid_dev']))
    Zs = mat(sp, M('Zstrip')); Zf = mat(sp, M('Zfar')); Ze = mat(sp, M('Zeta'))
    Zl = Zs + Zf
    forms = [('Q_eta', Qeta, tolQ), ('Q_level (ii)', Ql, tolR), ('R_level (ii)', R, tolR), ('Gamma_corr', Gam, tolQ),
             ('comb_D^rem (ii)', mat(sp, M('combD_%d' % MSEL)), tolR),
             ('Q_level (i) strip+far', Zl, tolQ), ('R_level (i) = (i) - Q_eta', Zl - Qeta, tolQ),
             ('Z strip zeros', Zs, tolQ), ('Z far zeros (dual json)', Zf, tolQ), ('Z L(eta) zeros<=40', Ze, tolQ)]
    C5f = "check5_%d.json" % p
    if os.path.exists(C5f):
        C5 = json.load(open(C5f)); n = len(sp); Cc = mp.matrix(n, n)
        for a, k in enumerate(sp):
            for b, l in enumerate(sp):
                Cc[a, b] = mp.mpf(C5['IX'][k][l]) - mp.mpf(C5['ZS'][k][l])
        Rc = Gam + lp * Nm + ce1 - Cc
        forms += [('comb_D^rem (contour shift X=%g)' % C5['X'], Cc, tolR), ('R_level (contour shift)', Rc, tolR),
                  ('Q_level (contour shift)', Qeta + Rc, tolR), ('R(ii) - R(contour shift)', R - Rc, tolR)]
        CSZ = C5['nzeros']
    for E in EXT:
        Zx = mat(sp, lambda v: mp.mpf(v), E['mats'])
        tag = os.path.basename(E['src'])
        forms += [('Z ext far zeros [%s, %d]' % (tag, E['n']), Zx, tolQ),
                  ('Q_level (i) strip+ext', Zs + Zx, tolQ), ('(ii) - (i)ext = omitted zeros', Ql - Zs - Zx, tolR)]
    sm = dict(binning_err_opnorm=s(binerr, 4), binning_err_prev=s(binerr2, 4), quad_err=s(quad, 4), tolR=s(tolR, 4), forms={})
    print("\n== span %s (dim %d): binning error (op norm, 2^%d vs 2^%d) %s [previous step %s]; quadrature %s; tol_R %s"
          % (spn, len(sp), mlev[-1], mlev[-2], s(binerr, 3), s(binerr2, 3), s(quad, 3), s(tolR, 3)))
    if mpw and spn == 'cosine':
        ref = [mp.mpf(x) for x in mpw['eta']['eig_fine']]
        evq = geig(Qeta, Nm)[0]
        dev = max(abs(a - b) for a, b in zip(evq, ref))
        print("   Q_eta vs pontryagin_index mp_window_%d (60 digits): max |eigenvalue diff| = %s (lowest %s vs %s)" % (N, s(dev, 3), s(evq[0], 12), s(ref[0], 12)))
        sm['Qeta_vs_mpwindow'] = s(dev, 3)
    for nm, X, tol in forms:
        ev, vecs = geig(X, Nm)
        cw, cs = mirror(vecs[0], Nm, M0)
        inr = inertia(ev, tol)
        normop = max(abs(ev[0]), abs(ev[-1]))
        sm['forms'][nm] = dict(ev=[s(x, 10) for x in ev], inertia=inr, lam_min=s(ev[0], 10), opnorm=s(normop, 6),
                               cos_w=s(cw, 5), cos_s=s(cs, 5))
        print("   %-34s inertia %-12s lam_min %-14s ||.|| %-11s mirror cos_w %s cos_s %s" % (nm, inr, s(ev[0], 8), s(normop, 5), s(cw, 4), s(cs, 4)))
        print("   %-34s ev: %s" % ('', " ".join(s(x, 5) for x in ev)))
    evl = {m: geig(Rm[m], Nm)[0] for m in mlev}
    evq = {m: geig(Qeta + Rm[m], Nm)[0] for m in mlev}
    trk = max(abs(a - b) for a, b in zip(evl[mlev[-1]], evl[mlev[-2]]))
    trkq = max(abs(a - b) for a, b in zip(evq[mlev[-1]], evq[mlev[-2]]))
    for m in mlev:
        print("   R_level  ev at binning 2^%d: %s" % (m, " ".join(s(x, 9) for x in evl[m])))
    for m in mlev:
        print("   Q_level  ev at binning 2^%d: %s" % (m, " ".join(s(x, 9) for x in evq[m])))
    def inertia_pe(ev1, ev0, floor):
        sh = [10 * abs(a - b) + floor for a, b in zip(ev1, ev0)]
        return [sum(1 for x, t in zip(ev1, sh) if x > t), sum(1 for x, t in zip(ev1, sh) if abs(x) <= t), sum(1 for x, t in zip(ev1, sh) if x < -t)]
    flo = 10 * max(quad, mp.mpf(F['comb_eta_grid_dev']))
    ipR = inertia_pe(evl[mlev[-1]], evl[mlev[-2]], flo); ipQ = inertia_pe(evq[mlev[-1]], evq[mlev[-2]], flo)
    print("   per-eigenvalue inertia (|lam_i| > 10 |shift_i| + 10 x quadrature floor): R_level %s, Q_level %s" % (ipR, ipQ))
    sm['inertia_R_pe'] = ipR; sm['inertia_Q_pe'] = ipQ
    tt = 10 * trk; ttq = 10 * trkq
    print("   eigenvalue tracking 2^%d vs 2^%d: max shift R %s, Q_level %s; inertia at 10x shift: R_level %s, Q_level %s"
          % (mlev[-1], mlev[-2], s(trk, 3), s(trkq, 3), inertia(evl[mlev[-1]], tt), inertia(evq[mlev[-1]], ttq)))
    sm['track_shift_R'] = s(trk, 3); sm['track_shift_Q'] = s(trkq, 3)
    sm['inertia_R_track'] = inertia(evl[mlev[-1]], tt); sm['inertia_Q_track'] = inertia(evq[mlev[-1]], ttq)
    sm['R_ev_levels'] = {m: [s(x, 10) for x in evl[m]] for m in mlev}
    summary['spans'][spn] = sm
json.dump(summary, open("summary_%d.json" % p, "w"), indent=1)
