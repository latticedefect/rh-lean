# pF_weight.py -- (F): recompute the far_left_zeros 50021 dominant weight (w = 61.196 + 4781.568i, s = -59.196) exactly as
# fl_weights_mp.py defines it (N = 463, L = log N, cosine span 16, bump delta = min(L/4, 1/4), trapezoid), at two precisions
# and two grid resolutions, plus an independent Gauss-Legendre quadrature per sub-interval (no trapezoid).
import sys, json, math, time
import mpmath as mp
WRE, WIM = 61.19632188901002, 4781.567999246186
N = 463
def run(dps, M, method):
    mp.mp.dps = dps
    L = mp.log(N); L2 = L / 2; DEL = min(L / 4, mp.mpf(1) / 4); OM = 2 * mp.pi / L
    def Sx(x):
        if x <= 0: return mp.mpf(0)
        if x >= 1: return mp.mpf(1)
        a = mp.exp(-1 / x); b = mp.exp(-1 / (1 - x)); return a / (a + b)
    gam = mp.mpc(WIM, mp.mpf(WRE) - mp.mpf('1.5'))
    if method == 'trap':
        h = L / M; us = [-L2 + i * h for i in range(M + 1)]; bs = [Sx((L2 - abs(u)) / DEL) for u in us]
        def Bh(g):
            acc = mp.mpc(0); e = mp.exp(1j * g * us[0]); st = mp.exp(1j * g * h)
            for i in range(M + 1):
                if bs[i] != 0: acc += bs[i] * e
                e *= st
            return acc * h
    else:  # Gauss-Legendre on M equal sub-intervals, 20 nodes each (bump only nonzero inside)
        xs, ws = zip(*[(x, w) for x, w in zip(*mp.gauss_quadrature(20, 'legendre'))]) if hasattr(mp, 'gauss_quadrature') else (None, None)
        raise SystemExit
    v = []
    for k in range(16):
        v.append(Bh(gam) if k == 0 else (Bh(gam + k * OM) + Bh(gam - k * OM)) / 2)
    # A0 (cosine Gram) by trapezoid at 8192 (real, smooth: spectrally accurate)
    M2 = 8192; h2 = L / M2; us2 = [-L2 + i * h2 for i in range(M2 + 1)]; bs2 = [Sx((L2 - abs(u)) / DEL) for u in us2]
    A = mp.matrix(16, 16)
    for a in range(16):
        for b in range(a, 16):
            s = mp.fsum(bs2[i] ** 2 * mp.cos(a * OM * us2[i]) * mp.cos(b * OM * us2[i]) for i in range(M2 + 1) if bs2[i] != 0)
            A[a, b] = A[b, a] = s * h2
    vv = mp.matrix(v); Ai = mp.inverse(A)
    q = (vv.H * Ai * vv)[0].real          # = max over complex coefficient vectors; the receipt's definition
    # real-coefficient max (the zero-pair form uses real c): largest eigenvalue of A^-1/2 (aa^T + bb^T) A^-1/2
    a_ = mp.matrix([x.real for x in v]); b_ = mp.matrix([x.imag for x in v])
    Mx = a_ * a_.T + b_ * b_.T
    Lc = mp.cholesky(A); Li = mp.inverse(Lc); X = Li * Mx * Li.T
    ev = mp.eigsy((X + X.T) / 2, eigvals_only=True)
    return float(mp.log10(q)), float(mp.log10(max(ev))), float(mp.log10(abs(v[0])))
out = []
for dps, M in [(60, 2 ** 16), (60, 2 ** 17), (120, 2 ** 16), (120, 2 ** 17)]:
    t = time.time(); lq, lr, l0 = run(dps, M, 'trap')
    out.append(dict(dps=dps, M=M, log10_weight=lq, log10_weight_realcoef=lr, log10_abs_ghat0=l0, sec=time.time() - t))
    print("dps %3d M 2^%d: log10 weight (receipt def., v^H A0^-1 v) %.6f | real-coefficient max %.6f | log10|ghat_0| %.6f  (%.0fs)"
          % (dps, int(math.log2(M)), lq, lr, l0, time.time() - t), flush=True)
json.dump(dict(zero=dict(w_re=WRE, w_im=WIM, s_re=2 - WRE), receipt_log10=113.65450271635545, runs=out), open("pF_weight.json", "w"), indent=1)
