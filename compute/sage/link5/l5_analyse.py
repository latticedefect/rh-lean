# l5_analyse.py -- P1/P3/P4 tables at 5003 from weil_5003.npz, pencil_5003.npz and the receipt's forms_5003_19.json.
# Generalised eigenvalues against A0 (L^2-orthonormal coordinates); Lean-basis (standard) inertia printed as a check.
import json, math, sys
import numpy as np
from l5core import gen_eig, inertia, sub, SPANS, RC
W = np.load("weil_5003.npz"); PZ = np.load("pencil_5003.npz")
W2 = np.load("weil_5003_x6.npz") if len(sys.argv) > 1 else None
p = 5003; N0 = 47
F = json.load(open(RC + "2026-10-25_dual_remainder/forms_5003_19.json"))
def fmat(key):
    M = np.full((22, 22), np.nan)
    for kl, e in F['mats'].items():
        k, l = map(int, kl.split(',')); M[k, l] = M[l, k] = float(e[key])
    return M
summary = {}
def ev_str(ev, k=4):
    return ", ".join("%.4g" % x for x in ev[:k]) + (" … " + ", ".join("%.4g" % x for x in ev[-2:]) if len(ev) > k else "")
def opn(X, A0):
    ev = gen_eig(X, A0); return float(np.max(np.abs(ev))), ev
rows_out = []
for tag in ('L/2', 'L/4', 'L/8'):
    A0f = W['%s_A0' % tag]
    Qeta = W['%s_Qeta' % tag]; Qlev = W['%s_Qlevel' % tag]; cD = W['%s_combD' % tag]
    Gam = W['%s_Gamma' % tag]; ce = W['%s_comb_eta1' % tag]
    cond = math.log(p / (108 * N0))
    R = Qlev - Qeta
    Zst = W['%s_Zstrip' % tag]; Zet = W['%s_Zeta' % tag]; Zf = W['%s_Zfar' % tag]
    for spn, idx in SPANS.items():
        A0 = sub(A0f, idx); S_ = lambda X: sub(X, idx)
        res = {}
        ev_eta = gen_eig(S_(Qeta), A0); ev_lev = gen_eig(S_(Qlev), A0)
        tolL = 1e-9 * np.max(np.abs(ev_lev)) + 1e-10
        tolE = 1e-12 * np.max(np.abs(ev_eta)) + 1e-13
        res['Qeta'] = dict(inertia=inertia(ev_eta, tolE), lmin=ev_eta[0], norm=np.max(np.abs(ev_eta)))
        res['Qlevel_cs'] = dict(inertia=inertia(ev_lev, tolL), l1=ev_lev[0], l2=ev_lev[1], norm=np.max(np.abs(ev_lev)), ev=ev_lev.tolist(), tol=tolL)
        # Lean basis (standard eigenvalues of the matrix itself)
        evs = np.linalg.eigvalsh(S_(Qlev)); res['Qlevel_cs']['inertia_leanbasis'] = inertia(evs, 1e-9 * np.max(np.abs(evs)))
        # zero side
        Qz = S_(Zst + Zf); evz = gen_eig(Qz, A0)
        res['Qlevel_zero'] = dict(inertia=inertia(evz, tolL), l1=evz[0], l2=evz[1], norm=np.max(np.abs(evz)),
                                  diff_vs_cs=float(np.max(np.abs(gen_eig(Qz - S_(Qlev), A0)))))
        if W2 is not None:
            Q2 = W2['%s_Qlevel' % tag]; ev2 = gen_eig(S_(Q2), A0)
            res['Qlevel_cs_X6'] = dict(inertia=inertia(ev2, tolL), l1=ev2[0], l2=ev2[1], weyl_vs_X5=float(np.max(np.abs(gen_eig(S_(Q2 - Qlev), A0)))), ev=ev2.tolist())
        if tag == 'L/2':
            Qii = fmat('arch108') + math.log(p / 108) * fmat('A0') + fmat('Gamma') - fmat('comb_eta1') - math.log(N0) * fmat('A0') - fmat('combD_19')
            evii = gen_eig(S_(Qii), A0)
            res['Qlevel_ii_receipt'] = dict(inertia=inertia(evii, tolL), l1=evii[0], l2=evii[1], ev=evii.tolist(),
                                            weyl_vs_cs=float(np.max(np.abs(gen_eig(S_(Qii) - S_(Qlev), A0)))))
            for k in ('A0', 'arch108', 'Gamma', 'comb_eta1'):
                mine = S_(W['%s_%s' % (tag, k)]); rec = S_(fmat(k))
                res['check_' + k] = float(np.max(np.abs(mine - rec)) / np.max(np.abs(rec)))
            res['check_combD_rel'] = float(np.max(np.abs(S_(cD) - S_(fmat('combD_19')))) / np.max(np.abs(S_(fmat('combD_19')))))
        # pieces of R_level = Gamma + cond*A0 + comb_eta1 - combD
        pieces = {'R_level': S_(R), 'Gamma_corr': S_(Gam), 'cond*A0': cond * A0, 'comb_eta1s': S_(ce), '-combD_rem': -S_(cD),
                  'combD_rem - (Gamma+cond*A0+comb_eta1s)': S_(cD - Gam - cond * A0f - ce)}
        res['pieces'] = {}
        for k, X in pieces.items():
            ev = gen_eig(X, A0); res['pieces'][k] = dict(norm=float(np.max(np.abs(ev))), inertia=inertia(ev, 1e-9 * np.max(np.abs(ev)) + 1e-12), lmin=float(ev[0]), lmax=float(ev[-1]))
        # (iv) strip-limited
        evs4 = gen_eig(S_(Qeta + Zst - Zet), A0)
        res['iv_strip_limited'] = dict(inertia=inertia(evs4, tolE), lmin=evs4[0], dist_to_Qeta=float(np.max(np.abs(gen_eig(S_(Zst - Zet), A0)))))
        # M0 bounds
        res['M0'] = dict(min_defect_any_vec=max(0.0, -ev_lev[1]), min_defect_photonfree=max(0.0, -ev_lev[0]), hypothesis_true=bool(ev_lev[1] >= -tolL))
        # pencil Grams
        res['pencil'] = {}
        for key in PZ.files:
            if not key.startswith(tag + '_') or key.endswith('dualpart_max'): continue
            G = S_(PZ[key])
            if not np.all(np.isfinite(G)): continue
            evg = gen_eig(G, A0); tg = 1e-10 * max(np.max(np.abs(evg)), 1e-300)
            Dl = S_(Qlev) - G; evd = gen_eig(Dl, A0); De = S_(Qeta) - G; eve = gen_eig(De, A0)
            # best scalar (a one-parameter FIT, for comparability with the record only)
            Li = np.linalg.inv(np.linalg.cholesky(A0)); q = Li @ S_(Qeta) @ Li.T; g = Li @ G @ Li.T
            c = float(np.sum(q * g) / max(np.sum(g * g), 1e-300)); dfit = float(np.linalg.norm(q - c * g) / np.linalg.norm(q))
            ql = Li @ S_(Qlev) @ Li.T; cl = float(np.sum(ql * g) / max(np.sum(g * g), 1e-300)); dfitl = float(np.linalg.norm(ql - cl * g) / np.linalg.norm(ql))
            res['pencil'][key[len(tag) + 1:]] = dict(inertia=inertia(evg, tg), rank=int(np.sum(np.abs(evg) > tg)), lmin=float(evg[0]), norm=float(np.max(np.abs(evg))),
                    delta_level_norm=float(np.max(np.abs(evd))), delta_level_inertia=inertia(evd, 1e-9 * np.max(np.abs(evd))),
                    delta_eta_norm=float(np.max(np.abs(eve))), delta_eta_inertia=inertia(eve, 1e-9 * np.max(np.abs(eve))),
                    dfit_eta=dfit, dfit_level=dfitl)
        summary['%s %s' % (tag, spn)] = res
json.dump(summary, open("analysis_5003.json", "w"), indent=1, default=lambda x: x.tolist() if hasattr(x, 'tolist') else float(x))
for k, r in summary.items():
    print("=" * 100); print(k)
    print("  Q_eta      inertia %s  lmin %.4g  norm %.4g" % (r['Qeta']['inertia'], r['Qeta']['lmin'], r['Qeta']['norm']))
    print("  Q_level cs inertia %s (Lean basis %s)  l1 %.6g  l2 %.6g  norm %.4g  tol %.2g" % (r['Qlevel_cs']['inertia'], r['Qlevel_cs']['inertia_leanbasis'], r['Qlevel_cs']['l1'], r['Qlevel_cs']['l2'], r['Qlevel_cs']['norm'], r['Qlevel_cs']['tol']))
    print("     spectrum: %s" % ", ".join("%.5g" % x for x in r['Qlevel_cs']['ev']))
    if 'Qlevel_cs_X6' in r: print("  Q_level cs X=6 inertia %s l1 %.6g l2 %.6g  Weyl |X6 - X5| %.3g" % (r['Qlevel_cs_X6']['inertia'], r['Qlevel_cs_X6']['l1'], r['Qlevel_cs_X6']['l2'], r['Qlevel_cs_X6']['weyl_vs_X5']))
    if 'Qlevel_ii_receipt' in r:
        q = r['Qlevel_ii_receipt']; print("  Q_level (ii) receipt inertia %s l1 %.6g l2 %.6g  Weyl |ii - cs| %.3g" % (q['inertia'], q['l1'], q['l2'], q['weyl_vs_cs']))
        print("     spectrum: %s" % ", ".join("%.5g" % x for x in q['ev']))
        print("  checks vs receipt (max rel entry): A0 %.1e arch108 %.1e Gamma %.1e comb_eta1 %.1e combD %.1e" % (r['check_A0'], r['check_arch108'], r['check_Gamma'], r['check_comb_eta1'], r['check_combD_rel']))
    z = r['Qlevel_zero']; print("  Q_level zero side (39 strip + 34 far) inertia %s l1 %.6g l2 %.6g; Weyl |z - cs| %.3g" % (z['inertia'], z['l1'], z['l2'], z['diff_vs_cs']))
    for k2, v in r['pieces'].items(): print("     piece %-42s norm %.4g inertia %s lmin %.4g" % (k2, v['norm'], v['inertia'], v['lmin']))
    print("  (iv) strip-limited inertia %s lmin %.4g dist to Q_eta %.4g" % (r['iv_strip_limited']['inertia'], r['iv_strip_limited']['lmin'], r['iv_strip_limited']['dist_to_Qeta']))
    print("  M0: min defect any vec %.4g ; photon-free %.4g ; hypothesis true: %s" % (r['M0']['min_defect_any_vec'], r['M0']['min_defect_photonfree'], r['M0']['hypothesis_true']))
    for k2, v in sorted(r['pencil'].items()):
        print("     pencil %-18s inertia %-12s rank %2d lmin %10.3g |Δlev| %10.4g Δlev inertia %-12s |Δη| %9.4g dfit(η) %.3f dfit(lev) %.3f"
              % (k2, v['inertia'], v['rank'], v['lmin'], v['delta_level_norm'], v['delta_level_inertia'], v['delta_eta_norm'], v['dfit_eta'], v['dfit_level']))
