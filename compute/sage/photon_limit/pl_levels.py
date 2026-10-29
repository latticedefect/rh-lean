# pl_levels.py OUT.json p1,p2,... : the photon-row level forms Q0^(X) = arch_p - comb_S0 - log N1 A0 - I_X[G_D0] (pcore's Q^(X)
# with S = D = G[0][0], the trivial-character CM row; N1 = 1 since the row is Fricke-self-dual) at the cached Brandt rows, against
# Q_K and Q_e0 on the six fixed spans; half-row check; the eta-row control Q^(X) vs Q_eta with the same machinery; and the
# Ramanujan-only bound (part 4). Run with sage -python.
import sys, os, json, time, math
import numpy as np
from pl_core import Target, A46, eig, SPANS, sub, I_X, logderiv_coeffs, comb
from l5core import BR, FIXCELL, gen_eig

OUT = sys.argv[1]; PS = [int(x) for x in sys.argv[2].split(',')]
XS = [float(x) for x in os.environ.get("PL_XS", "2.5,3,3.5,5").split(",")]
t0 = time.time()
def log(*a): print("[%6.1fs]" % (time.time() - t0), *a, flush=True)

def series(D, nmax=None):
    D = D.copy(); D[0] = 0
    if nmax: D[nmax + 1:] = 0
    nz = np.nonzero(D)[0]; N1 = int(nz[0]); nz = nz[nz > N1]
    return N1, np.log(nz / N1), D[nz] / D[N1]

def opnorm_A0(M, A0, idx):
    Lc = np.linalg.cholesky(sub(A0, idx)); Li = np.linalg.inv(Lc)
    X = Li @ sub(M, idx) @ Li.T; X = (X + X.T) / 2
    return float(np.max(np.abs(np.linalg.eigvalsh(X))))

def ram_bound(T, idx, deg=2, sides=2):
    """sides * sum_{n = q^k < e^{2a}} deg log q n^{-1/2} ||A(log n)||_{A0}: the prime side's worst case under |alpha_q| <= 1."""
    L = 2 * T.a; b = 0.0
    for n in range(2, int(math.exp(L)) + 2):
        q = None
        for d in range(2, n + 1):
            if n % d == 0: q = d; break
        m = n
        while m % q == 0: m //= q
        if m != 1 or math.log(n) >= L: continue
        b += deg * math.log(q) / math.sqrt(n) * opnorm_A0(T.sp.corr(math.log(n)), T.A0, idx)
    return sides * b

def min_vperp(Q, T, spn):
    return float(eig(Q, T.A0, spn, T.v)[0])

res = dict(XS=XS, levels={}, targets={})
TG = {k: Target(a) for k, a in A46.items()}
for k, T in TG.items():
    r = {}
    for spn in ('cos', 'thesis'):
        idx = SPANS[spn]
        B2 = ram_bound(T, idx)
        archK = T.arch3 + T.P; arche0 = T.arch108 + T.P
        r[spn] = dict(ram_bound=B2,
                      QK_true_min=float(eig(T.QK, T.A0, spn)[0]), QK_true_vperp=min_vperp(T.QK, T, spn),
                      archK_min=float(eig(archK, T.A0, spn)[0]), archK_vperp=min_vperp(archK, T, spn),
                      arche0_min=float(eig(arche0, T.A0, spn)[0]), arche0_vperp=min_vperp(arche0, T, spn))
        r[spn]['cert_QK_full'] = r[spn]['archK_min'] - B2; r[spn]['cert_QK_vperp'] = r[spn]['archK_vperp'] - B2
        r[spn]['cert_Qe0_vperp'] = r[spn]['arche0_vperp'] - B2
        log("target %s %s: Ramanujan bound %.4g; arch3+P min %.4g (v-perp %.4g) -> cert full %.4g, v-perp %.4g; true Q_K min %.3g (v-perp %.3g); Q_e0 cert v-perp %.4g" % (
            k, spn, B2, r[spn]['archK_min'], r[spn]['archK_vperp'], r[spn]['cert_QK_full'], r[spn]['cert_QK_vperp'],
            r[spn]['QK_true_min'], r[spn]['QK_true_vperp'], r[spn]['cert_Qe0_vperp']))
    res['targets'][k] = r

for p in PS:
    ETA = p in FIXCELL
    if ETA:   # cached brandt_rows levels: photon row G[0][0] (= its Fricke dual), eta row G[1][1] and its dual for the control
        Z = np.load(BR + "rows_%d.npz" % p)
        S0 = Z["G"][0][0].real.copy(); D0 = Z["D_f%d_r0" % FIXCELL[p]].real.copy()
        assert np.array_equal(S0, D0)
        Se = Z["G"][1][1].real.copy(); De = Z["D_f%d_r1" % FIXCELL[p]].real.copy()
    else:     # class levels: photon row from pl_rows.sage (rows0_<p>.npz in PL_ROWS); the trivial-character row is
              # Fricke-self-dual by construction (sum over all cell pairs), so D0 = S0; no eta control here
        S0 = np.load(os.path.join(os.environ["PL_ROWS"], "rows0_%d.npz" % p))["S0"].astype(float)
        Se = S0.copy(); De = S0.copy()
    S0[0] = 0; Se[0] = 0; De[0] = 0
    NM = len(S0) - 1
    out = dict(NMAX=NM, forms={})
    for k, T in TG.items():
        sp = T.sp; M = int(math.exp(2 * T.a)) + 1
        cS0 = comb(sp, logderiv_coeffs(S0, M)); cSe = comb(sp, logderiv_coeffs(Se, M))
        Qeta = T.arch108 - 2 * T.Pc['comb_eta1']
        archp = T.arch108 + math.log(p / 108) * T.A0 + T.Gamma
        N1, lr, r = series(S0); N1h, lrh, rh = series(S0, NM // 2)
        N1e, lre, re_ = series(De); N1eh, lreh, reh = series(De, NM // 2)
        fk = {}
        for X in XS:
            I0, inf0 = I_X(sp, lr, r, X); I0h, _ = I_X(sp, lrh, rh, X)
            Ie, infe = I_X(sp, lre, re_, X); Ieh, _ = I_X(sp, lreh, reh, X)
            Q0 = archp - cS0 - math.log(N1) * T.A0 - I0; Q0h = archp - cS0 - I0h
            Qe = archp - cSe - math.log(N1e) * T.A0 - Ie; Qeh = archp - cSe - math.log(N1eh) * T.A0 - Ieh
            row = dict(N1=N1, N1_eta=N1e, min_den=inf0['min_den'], min_den_eta=infe['min_den'])
            for spn in ('cos', 'thesis'):
                idx = SPANS[spn]
                def rd(A, B): return float(np.linalg.norm(sub(A - B, idx), 2) / np.linalg.norm(sub(B, idx), 2))
                e0 = eig(Q0, T.A0, spn); B2 = res['targets'][k][spn]['ram_bound']
                # log p fit: Q0 - Q_e0 against log(p/108) A0 (least squares coefficient over the span block)
                dlt = sub(Q0 - T.Qe0, idx); a0 = sub(T.A0, idx)
                coef = float(np.sum(dlt * a0) / np.sum(a0 * a0))
                row[spn] = dict(
                    min=float(e0[0]), min_vperp=min_vperp(Q0, T, spn), neg=int(np.sum(e0 < 0)),
                    rel_QK=rd(Q0, T.QK), rel_Qe0=rd(Q0, T.Qe0), rel_QK_nopole=rd(Q0, T.QK_nopole),
                    halfrow=rd(Q0h, Q0), A0coef_of_Q0_minus_Qe0=coef,
                    rel_Q0_minus_logp=rd(Q0 - math.log(p / 108) * T.A0, T.Qe0),
                    eta_min=float(eig(Qe, T.A0, spn)[0]) if ETA else None, eta_rel_Qeta=rd(Qe, Qeta) if ETA else None,
                    eta_halfrow=rd(Qeh, Qe) if ETA else None,
                    cert_ram_vperp=min_vperp(Q0 + cS0, T, spn) - B2 / 2)
                log("p=%d %s %s X=%.1f: photon Q0 min %.4g (v-perp %.4g, neg %d), rel to Q_K %.3f, to Q_e0 %.3f, A0-coef of Q0-Q_e0 %.3f (log(p/108) = %.3f), half-row %.1e | eta control: min %.4g, rel to Q_eta %.4f, half-row %.1e | Ramanujan cert (S side) %.3g" % (
                    p, k, spn, X, e0[0], row[spn]['min_vperp'], row[spn]['neg'], row[spn]['rel_QK'], row[spn]['rel_Qe0'], coef,
                    math.log(p / 108), row[spn]['halfrow'], row[spn]['eta_min'] or float('nan'), row[spn]['eta_rel_Qeta'] or float('nan'),
                    row[spn]['eta_halfrow'] or float('nan'), row[spn]['cert_ram_vperp']))
            fk[str(X)] = row
        out['forms'][k] = fk
    res['levels'][str(p)] = out
    json.dump(res, open(OUT, "w"), indent=1)
log("wrote", OUT)
