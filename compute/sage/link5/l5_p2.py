# l5_p2.py -- P2: fixed support (a = log46/2, /4, /8), growing p. Located far zeros of P_D (far_left_zeros receipt) on the
# fixed spans: single-zero weights max_V |ghat(gamma)|^2/||g||^2 (log10) and the partial far-zero form
# Z_far,located = sum 2 Re ghat ghat^T (signature of the located part only), in mpmath (the weights reach 1e300).
# Dual-free pieces are p-independent on a fixed span except the conductor coefficient log(p/108N0).
# Usage: sage -python l5_p2.py p
import sys, json, math, time
import numpy as np, mpmath as mp
from l5core import *
mp.mp.dps = 60
T0 = time.time()
p = int(sys.argv[1]); N0 = p // 108 + 1
FL = RC + "2026-10-26_far_left_zeros/data/"
files = {5003: ["../../2026-10-25_dual_remainder/farzeros_5003_all.json"],
         20021: ["zeros_P3a_eta_20021.json", "zeros_P3b_eta_20021.json"],
         50021: ["zeros_P3a_eta_50021_merged.json", "zeros_P3gap_eta_50021.json", "zeros_P3b_eta_50021.json"]}[p]
zs = []
for f in files:
    d = json.load(open(FL + f)); zs += [(z['w_re'], z['w_im']) for z in d['zeros']]
zs = sorted(set((round(x, 9), round(y, 9)) for x, y in zs))
print("p=%d N0=%d: %d located far zeros (Re w %.2f..%.2f, Im <= %.0f); cond coefficient log(p/108N0) = %.5f"
      % (p, N0, len(zs), min(z[0] for z in zs), max(z[0] for z in zs), max(z[1] for z in zs), math.log(p / (108 * N0))))
L5 = math.log(46); AS = {'L/2': L5 / 2, 'L/4': L5 / 4, 'L/8': L5 / 8}
out = {}
for tag, a in AS.items():
    sp = Span(a, MC=2 ** 16)   # 2^16: T*dx < 0.5 up to height 8000 (2^13 aliased above ~6600 at a = L/2)
    # scaled ghat: ghat(T + iY) = e^{Y a} * [int g(w) e^{iTw} e^{-Y(w + a)} dw]
    vecs = []
    for (x, y) in zs:
        Y = x - 1.5; T = -y   # gamma = -i(rho - 1/2), rho = 2 - w; conj pair handled by 2 Re
        E = np.exp(1j * T * sp.w - Y * (sp.w + a)) * sp.wt
        vecs.append((Y * a, sp.G @ E))
    for spn, idx in SPANS.items():
        A0 = sub(sp.A0, idx); Lc = np.linalg.cholesky(A0); Li = np.linalg.inv(Lc)
        wts = []
        for (lsc, v) in vecs:
            u = Li @ v[idx]; Mx = np.outer(u.real, u.real) + np.outer(u.imag, u.imag)
            wts.append(2 * lsc / math.log(10) + math.log10(max(np.linalg.eigvalsh(Mx)[-1], 1e-300)))
        order = np.argsort(wts)[::-1]
        top = [(round(2 - zs[i][0], 3), round(zs[i][1], 2), round(wts[i], 2)) for i in order[:5]]
        # partial form in mpmath (generalised, L^2-orthonormal coordinates)
        m = len(idx); Z = mp.zeros(m, m)
        for (lsc, v) in vecs:
            u = Li @ v[idx]; s = mp.e ** (2 * mp.mpf(lsc))
            ur = [mp.mpf(float(t)) for t in u.real]; ui = [mp.mpf(float(t)) for t in u.imag]
            for i in range(m):
                for j in range(m):
                    Z[i, j] += 2 * s * (ur[i] * ur[j] - ui[i] * ui[j])
        ev = sorted(mp.eigsy(Z, eigvals_only=True))
        mx = max(abs(e) for e in ev); tol = mx * mp.mpf(10) ** -12
        nneg = sum(1 for e in ev if e < -tol); npos = sum(1 for e in ev if e > tol)
        out['%s %s' % (tag, spn)] = dict(top_weights_log10=top, partial_inertia_resolved=(npos, m - npos - nneg, nneg),
                                         partial_norm_log10=float(mp.log10(mx)), partial_lmin_log10=float(mp.log10(-ev[0])) if ev[0] < 0 else None)
        print("[%5.1fs] %s %-6s top weights (s, Im, log10 w): %s | located far-zero form: resolved inertia %s, |λ|max 1e%.1f"
              % (time.time() - T0, tag, spn, top[:3], out['%s %s' % (tag, spn)]['partial_inertia_resolved'], float(mp.log10(mx))), flush=True)
json.dump(dict(p=p, N0=N0, nzeros=len(zs), files=files, res=out), open("p2_%d.json" % p, "w"), indent=1)
