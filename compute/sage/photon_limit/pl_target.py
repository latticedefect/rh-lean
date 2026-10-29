# pl_target.py OUT.json : the target forms Q_K, Q_K - P, Q_K on v^perp, Q_e0 on the six fixed spans, and the normalisation check
# (zero sums of zeta and L(chi_{-3}) from PARI lfunzeros, first zeta zeros against mpmath zetazero; the local-factor zeros of
# (1 + 2 4^-s)(1 - 3^-s + 3 9^-s) against Q_e0 - Q_K). Run with sage -python (PARI through cypari2).
import sys, json, time, math
import numpy as np
import mpmath as mpm
import cypari2
from pl_core import Target, A46, eig, SPANS, sub, zero_form

OUT = sys.argv[1]; t0 = time.time()
pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
def log(*a): print("[%6.1fs]" % (time.time() - t0), *a, flush=True)

TMAX = 1000
zz = [float(x) for x in pari('lfunzeros(lfuncreate(1), %d)' % TMAX)]
zc = [float(x) for x in pari('lfunzeros(lfuncreate(-3), %d)' % TMAX)]
zk = [float(x) for x in pari('lfunzeros(lfuncreate(x^2+x+1), 200)')]
log("PARI zeros to T = %d: zeta %d, L(chi_-3) %d; zeta_K to 200: %d (= %d + %d: %s)" % (
    TMAX, len(zz), len(zc), len(zk), sum(1 for z in zz if z <= 200), sum(1 for z in zc if z <= 200),
    len(zk) == sum(1 for z in zz if z <= 200) + sum(1 for z in zc if z <= 200)))
mp = [float(mpm.zetazero(n).imag) for n in range(1, 11)]
dz = max(abs(a - b) for a, b in zip(mp, zz[:10]))
log("mpmath zetazero 1..10 vs PARI: max |diff| = %.2e" % dz)

# local-factor zeros (all on Re s = 1/2): gamma = pi(2k+1)/log 4 and +-(theta + 2 pi k)/log 3, theta = atan(sqrt 11)
th = math.atan(math.sqrt(11))
loc = []
for k in range(-3000, 3000):
    g4 = math.pi * (2 * k + 1) / math.log(4)
    if abs(g4) <= TMAX: loc.append(g4)
    for sg in (1, -1):
        g3 = sg * (th + 2 * math.pi * k) / math.log(3)
        if abs(g3) <= TMAX: loc.append(g3)

res = dict(T=TMAX, n_zeta=len(zz), n_chi=len(zc), mp_vs_pari=dz, forms={})
for key, a in A46.items():
    T = Target(a)
    def zsum(T_cut):
        zs = [(0.5, g, 1) for g in zz if g <= T_cut] + [(0.5, g, 1) for g in zc if g <= T_cut]
        return zero_form(T.sp, zs)
    Z1000 = zsum(TMAX); Z500 = zsum(500)
    Zloc = T.sp.ghat(np.array(loc)).real; Zloc = Zloc @ Zloc.T
    r = dict(a=a)
    for spn in ('cos', 'thesis'):
        idx = SPANS[spn]
        def rd(X, Y): return float(np.linalg.norm(sub(X - Y, idx), 2) / np.linalg.norm(sub(Y, idx), 2))
        ev = eig(T.QK, T.A0, spn); evp = eig(T.QK, T.A0, spn, T.v); evn = eig(T.QK_nopole, T.A0, spn)
        eve = eig(T.Qe0, T.A0, spn); evd = eig(T.Qe0 - T.QK, T.A0, spn)
        r[spn] = dict(
            QK_min=float(ev[0]), QK_max=float(ev[-1]), QK_vperp_min=float(evp[0]), QK_nopole_min=float(evn[0]),
            QK_nopole_neg=int(np.sum(evn < 0)), Qe0_min=float(eve[0]), Qe0_minus_QK_min=float(evd[0]),
            zerosum_rel_T1000=rd(Z1000, T.QK), zerosum_rel_T500=rd(Z500, T.QK),
            local_rel=rd(Zloc, T.Qe0 - T.QK),
            diag_formula=[float(T.QK[k, k]) for k in idx[:4]], diag_zeros=[float(Z1000[k, k]) for k in idx[:4]])
        log("%s %s: Q_K min %.6g (v-perp %.6g; no-pole min %.6g, %d neg); Q_e0 min %.6g; Q_e0 - Q_K min %.3g; zero sum rel %.2e (T=500 %.2e); local-zeros rel %.2e" % (
            key, spn, ev[0], evp[0], evn[0], np.sum(evn < 0), eve[0], evd[0], r[spn]['zerosum_rel_T1000'], r[spn]['zerosum_rel_T500'], r[spn]['local_rel']))
        log("   diag Q_K formula %s  zeros %s" % (np.round(r[spn]['diag_formula'], 6), np.round(r[spn]['diag_zeros'], 6)))
    res['forms'][key] = r
json.dump(res, open(OUT, "w"), indent=1)
log("wrote", OUT)
