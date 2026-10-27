# fl_qinf_classes.py -- E2b: zeros of the limit series Q_inf^{(m0)}(e^{-tau}) = sum_k r_K(m0 + 108k) e^{-tau k} (normalised by
# its first nonzero coefficient) for every class m0 = 108 N0 - p, p prime = 2 mod 3 (m0 = 1 mod 6, 0 < m0 < 108),
# in the tau-box [0.03, 2] x (0, 2 pi] (one period), K = 2000 terms (e^{-0.03 K} = e^{-60}); zero-free bound tau_free.
import sys, json, math, numpy as np
sys.path.insert(0, '.')
from fl_rows import qinf_series
import fl_core
out = {}
for m0 in range(1, 108, 6):
    ds, k0 = qinf_series(m0, K=2000)
    X = np.linspace(0.03, 2.0, 198); Y = np.linspace(1e-5, 2 * math.pi, 64)
    zs, st = fl_core.find_zeros(ds, X, Y, hcap=0.05, scale=X[1] - X[0])
    f = lambda t: float(np.sum(np.abs(ds.a[1:]) * np.exp(-t * ds.lam[1:]))) - 1
    lo, hi = 1e-3, 50.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if f(mid) > 0: lo = mid
        else: hi = mid
    taus = sorted([complex(z['w_re'], z['w_im']) for z in zs], key=lambda t: -t.real)
    out[m0] = dict(k0=int(k0), first_coeffs=[float(c) for c in ds.a[:6]], first_k=[int(k) for k in ds.lam[:6]], count=len(zs), winding=st['total_winding'],
                   tau=[[t.real, t.imag] for t in taus], max_re_tau=taus[0].real if taus else None, tau_free=hi,
                   max_resid=max([z['resid'] for z in zs]) if zs else None)
    print("m0 = %3d (k0 = %d, c = %s at k = %s): %2d zeros in [0.03,2] x (0,2pi] (winding %d); max Re tau = %s; zero-free for Re tau > %.4f" % (
        m0, k0, [round(float(c), 3) for c in ds.a[:4]], [int(k) for k in ds.lam[:4]], len(zs), st['total_winding'],
        "%.5f" % taus[0].real if taus else "-", hi), flush=True)
json.dump(out, open("qinf_classes.json", "w"), indent=1)
