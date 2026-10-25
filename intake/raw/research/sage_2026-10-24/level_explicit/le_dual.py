# Part B: the dual side. (i) N0, log N0 vs log N, log(p/108); first normalised coefficients D(n)/D(N0) and the first
# log-derivative coefficients ctilde on the frequencies log(n/N0); (ii) zeros of P_D(w) with Re w > 2.95, 0 < Im w <= TMAX
# (= zeros of Lambda_S at s = 2 - w with Re s < -0.95), by boundary winding + Newton:
#   Re w in [2.95, 5]: Lambda_D(w) = Lambda_S(2 - w) by fz_common.QR (smin = -3.3);  Re w >= 5: P_D Dirichlet series (n <= NMAX).
# Usage: python3 le_dual.py p XMAX TMAX  -> dual_<p>.json
import sys, os, math, time, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "forward_zeros"))
from fz_common import load, QR, band_alpha
import numpy as np
p = int(sys.argv[1]); XMAX = float(sys.argv[2]); TMAX = float(sys.argv[3])
T0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - T0), *a, flush=True)
d = load(p, "eta"); D = d["D"]; S = d["S"]; N = d["N"]; nz = np.nonzero(D)[0]; n0 = int(nz[0])
out = dict(p=p, N=N, N0=n0, logN0=math.log(n0), logN=math.log(N), log_p108=math.log(p / 108), p_over_N0=p / n0,
           log_108N0_over_p=math.log(108 * n0 / p), D_N0=float(D[n0]))
log("N = %d, N0 = %d, D(N0) = %g; log N0 = %.6f, log N = %.6f, log(p/108) = %.6f, p/N0 = %.3f, log(108 N0/p) = %.5f"
    % (N, n0, D[n0], math.log(n0), math.log(N), math.log(p / 108), p / n0, math.log(108 * n0 / p)))
# first normalised coefficients and exact log-derivative coefficients on the first frequencies
# (products of two ratios start at (N0+1)^2/N0^2 > (N0+2)/N0, so for n < N0 + N0^... the first-order term is exact
#  for frequencies below 2 log((N0+1)/N0) only; we list first-order values and the first collision)
ratios = [(int(n), float(D[n] / D[n0]), math.log(n / n0)) for n in nz[1:13]]
out["first_ratios"] = ratios
lam1 = math.log((n0 + 1) / n0)
log("D(n)/D(N0) for the first 12 n > N0:", ["%d:%+.2f" % (n, r) for (n, r, l) in ratios])
log("ctilde(log(n/N0)) = log(n/N0) D(n)/D(N0) exactly for log(n/N0) < 2 log((N0+1)/N0) = %.5f, i.e. n <= %d:" % (2 * lam1, int(n0 * ((n0 + 1) / n0) ** 2)),
    ["%d:%+.4f" % (n, l * r) for (n, r, l) in ratios if l < 2 * lam1])
srat = [float(np.sum(np.abs(D[nz[1:]] / D[n0]) * (nz[1:] / n0) ** (-x))) for x in (3, 10, 40, 160)]
out["sum_abs_R"] = dict(zip(["3", "10", "40", "160"], srat))
log("sum_n |D(n)/D(N0)| (n/N0)^-x at x = 3, 10, 40, 160: %s  (the remainder R is not small until x ~ %s)" % (["%.3g" % v for v in srat], "N0"))
lr = np.log(nz / n0); c = D[nz] / D[n0]
def F(w):        # 1 + R(w)
    w = np.atleast_1d(np.asarray(w, complex)); o = np.zeros(w.shape, complex)
    for k in range(0, len(w), 1000): o[k:k + 1000] = np.exp(-np.outer(w[k:k + 1000], lr)) @ c
    return o
def Fd(w):
    w = np.atleast_1d(np.asarray(w, complex)); E = np.exp(-np.outer(w, lr))
    return E @ c, -(E @ (c * lr))
QRS = {}
def qr(t):
    k = min(int(abs(t) // 10), 40)
    if k not in QRS: QRS[k] = QR(d, band_alpha(min(10.0 * (k + 1), 40.0)), tmax=10.0 * (k + 1) + 2, smin=-3.3)
    return QRS[k]
def LamD(w):     # Lambda_D(w) = Lambda_S(2 - w), via QR
    w = np.atleast_1d(np.asarray(w, complex)); o = np.zeros(w.shape, complex)
    for i, ww in enumerate(w): o[i] = qr((2 - ww).imag).lam([2 - ww])[0]
    return o
def wind(f, x0, x1, y0, y1, h):
    def seg(a, b):
        m = max(2, int(math.ceil(abs(b - a) / h))); return [a + (b - a) * j / m for j in range(m)]
    path = [complex(x, y0) for x in seg(x0, x1)] + [complex(x1, y) for y in seg(y0, y1)] + \
           [complex(x, y1) for x in seg(x1, x0)] + [complex(x0, y) for y in seg(y1, y0)]
    path.append(path[0]); v = f(np.array(path)); st = np.angle(v[1:] / v[:-1])
    return float(np.sum(st) / 2 / math.pi), float(np.max(np.abs(st)))
zeros = []
# Dirichlet region: cells of 1 x 2 for Re w in [5, XMAX] restricted to where zeros exist (coarse winding first)
edges = [5, 8, 12, 20, 40, 80, 160, 320, 640]
edges = [e for e in edges if e < XMAX] + [XMAX]
tot = {}
for a, b in zip(edges[:-1], edges[1:]):
    wn, ms = wind(F, a, b, 0.0005, TMAX, 0.01); tot["%g-%g" % (a, b)] = round(wn, 3)
    log("Dirichlet region Re w in [%g, %g], Im in (0, %g]: winding %.4f (max step %.2f)" % (a, b, TMAX, wn, ms))
    if round(wn) > 0:
        # locate on a grid of cells
        xs = np.arange(a, b + 1e-9, 0.25); ys = np.arange(0.0005, TMAX + 0.25, 0.25)
        G = np.array([F(x + 1j * ys) for x in xs])
        dS = np.angle(G[1:, :] / G[:-1, :]); dT = np.angle(G[:, 1:] / G[:, :-1])
        W = np.rint((dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi))
        for (i, j) in np.argwhere(W != 0):
            w = complex(xs[i] + 0.125, ys[j] + 0.125)
            for it in range(80):
                f0, f1 = Fd([w]); st = f0[0] / f1[0]; w -= st
                if abs(st) < 1e-13: break
            zeros.append(dict(w_re=w.real, w_im=w.imag, s_re=2 - w.real, s_im=-w.imag, mult=int(W[i, j]), src="dirichlet", resid=float(abs(F([w])[0]))))
out["winding_dirichlet"] = tot
# QR region Re w in [2.95, 5] (optional 4th arg 'qr'; NOT reliable: QR is not accurate for Re s < -1, see RESULTS)
wn, ms = (0.0, 0.0) if 'qr' not in sys.argv[4:] else (None, None)
if wn is None: wn, ms = wind(LamD, 2.95, 5.0, 0.0005, min(TMAX, 60.0), 0.02)
out["winding_qr_2.95_5"] = wn
log("QR region Re w in [2.95, 5], Im in (0, %g]: winding %.4f (max step %.2f)" % (min(TMAX, 60.0), wn, ms))
if round(wn) > 0:
    xs = np.arange(2.95, 5.0 + 1e-9, 0.05); ys = np.arange(0.0005, min(TMAX, 60.0) + 0.05, 0.05)
    G = np.array([LamD(x + 1j * ys) for x in xs])
    dS = np.angle(G[1:, :] / G[:-1, :]); dT = np.angle(G[:, 1:] / G[:, :-1])
    W = np.rint((dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi))
    for (i, j) in np.argwhere(W != 0):
        s = 2 - complex(xs[i] + 0.025, ys[j] + 0.025)
        ok = True
        for it in range(80):
            L0, L1 = qr(s.imag).lam_d([s]); st = L0[0] / L1[0]
            if not np.isfinite(st): ok = False; break
            if abs(st) > 0.05: st *= 0.05 / abs(st)
            s -= st
            if abs(st) < 1e-13: break
        if not ok: continue
        qa = QR(d, band_alpha(min(10.0 * (int(abs(s.imag) // 10) + 1), 40.0)), A=1.3, tmax=abs(s.imag) + 12, smin=-3.3)
        st = abs(qa.lam([s])[0] / qr(s.imag).lam_d([s])[1][0])
        zeros.append(dict(w_re=2 - s.real, w_im=-s.imag, s_re=s.real, s_im=s.imag, mult=int(W[i, j]), src="qr", resid=float(abs(st))))
zeros.sort(key=lambda z: z["w_im"])
for z in zeros:
    log("  zero of P_D at w = %.10f + %.10f i  <->  Lambda_S zero at s = %.10f %+.10f i  (%s, mult %d)" % (z["w_re"], z["w_im"], z["s_re"], z["s_im"], z["src"], z["mult"]))
out["far_zeros"] = zeros
json.dump(out, open("dual_%d.json" % p, "w"), indent=1)
log("done")
