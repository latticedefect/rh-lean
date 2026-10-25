"""
260_tilt_cost_on_minimizers.sage (2026-09-01)

The sigma-tilt (H-228) on the Weil-form minimizers of 255. For g = sum c_j cos(j pi w/a)
on [-a,a], a = log(x)/2, the tilted window g_tau(w) = g(w) e^{tau w} and the corrected
tilted functional
  F_x(tau) = 2 M_tau(-1/2) M_tau(+1/2) + (1/pi) int_0^inf |ghat_tau(t)|^2 k(t) dt
             - 2 sum_{n<=x} Lambda(n)/sqrt(n) A_tau(log n),
  M_tau(c) = int g e^{(tau+c) w},  ghat_tau(t) = int g e^{tau w} e^{i t w},
  A_tau(u) = int g(w) g(w+u) e^{tau(2w+u)} dw.
Closed forms: int_{-a}^a cos(al w) e^{z w} dw = 2 (-1)^j z sinh(z a)/(z^2 + al^2), al = j pi/a
(complex z allowed). Autocorrelation by Gauss-Legendre in w. Arch integral on GL pieces
of [0, 400] with k from mpmath digamma. Minimizers: eigenvectors of the 255 form
(cosine basis N=32), mpmath eigsy at 40 digits. Reports F at tau in {0, +-0.005, +-0.01,
+-0.02, +-0.04}, the evenness gate, F''(0) by central differences (Richardson),
lambda_min(x), and the reference raised-cosine window. Receipt:
_out/260_tilt_cost_on_minimizers.json
"""
import json, os, time
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss

os.makedirs("_out", exist_ok=True)
OUT = "_out/260_tilt_cost_on_minimizers.json"
out = {}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)


mp.mp.dps = 20
K0f = float(mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi))


def rho_mp(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def rho_tail(L):
    return float(mp.quad(rho_mp, [mp.mpf(L), mp.inf]))


def archKernel(tau):
    return float(mp.re(mp.digamma(mp.mpc(mp.mpf(1) / 4, mp.mpf(tau) / 2))) - mp.log(mp.pi))


def vonMangoldt(n):
    if n < 2:
        return 0.0
    m, p = n, 2
    while p * p <= m:
        if m % p == 0:
            k = m
            while k % p == 0:
                k //= p
            return float(np.log(p)) if k == 1 else 0.0
        p += 1
    return float(np.log(m))


# ---- the 255 form in the cosine basis (w-space, exact autocorrelations) ----
NGL = 2000
_s, _ws = leggauss(NGL)
_s = 0.5 * (_s + 1.0)
_ws = 0.5 * _ws


def rho_np(u):
    return 2.0 * np.exp(-u / 2.0) / (-np.expm1(-2.0 * u))


def A_ij_np(i, j, u, a):
    al = i * np.pi / a
    be = j * np.pi / a
    lo = -a
    hi = a - u
    if i == 0 and j == 0:
        I1 = hi - lo
    else:
        s = al + be
        I1 = (np.sin(s * hi + be * u) - np.sin(s * lo + be * u)) / s
    if i == j:
        I2 = (hi - lo) * np.cos(be * u)
    else:
        d = al - be
        I2 = (np.sin(d * hi - be * u) - np.sin(d * lo - be * u)) / d
    return 0.5 * (I1 + I2)


def gram_diag(N, a):
    return np.array([2 * a if j == 0 else a for j in range(N)])


def pole_vec(N, a):
    return np.array([(-1) ** j * np.sinh(a / 2) / ((j * np.pi / a) ** 2 + 0.25) for j in range(N)])


def energy_matrix(N, a):
    L = 2 * a
    u = L * _s ** 2
    wu = _ws * 2 * L * _s
    r = rho_np(u) * wu
    tail = rho_tail(L)
    Gd = gram_diag(N, a)
    E = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else 0.0
            E[i, j] = E[j, i] = np.sum(r * (gij - A_ij_np(i, j, u, a))) + gij * tail
    return E


def shift_matrix(N, a, t):
    Gd = gram_diag(N, a)
    if t >= 2 * a:
        return np.diag(Gd)
    C = np.zeros((N, N))
    tt = np.array([t])
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else 0.0
            C[i, j] = C[j, i] = gij - A_ij_np(i, j, tt, a)[0]
    return C


def minimizer(x, N, dps=40):
    L = float(np.log(x))
    a = L / 2
    Gd = gram_diag(N, a)
    P = pole_vec(N, a)
    E = energy_matrix(N, a)
    ns = [n for n in range(2, int(np.floor(x)) + 1) if vonMangoldt(n) > 0]
    comb = np.zeros((N, N))
    Sx = 0.0
    for n in ns:
        w = vonMangoldt(n) / np.sqrt(n)
        Sx += w
        comb += 2 * w * shift_matrix(N, a, float(np.log(n)))
    Q = 2 * np.outer(P, P) + E + comb + (K0f - 2 * Sx) * np.diag(Gd)
    Ginvh = np.diag(1 / np.sqrt(Gd))
    M = Ginvh @ Q @ Ginvh
    M = 0.5 * (M + M.T)
    mp.mp.dps = dps
    Mmp = mp.matrix(N, N)
    for i in range(N):
        for j in range(N):
            Mmp[i, j] = mp.mpf(float(M[i, j]))
    Ev, Vv = mp.eigsy(Mmp)
    idx = sorted(range(N), key=lambda k: Ev[k])
    lam = float(Ev[idx[0]])
    v = np.array([float(Vv[i, idx[0]]) for i in range(N)])
    c = v / np.sqrt(Gd)          # coefficients in the un-normalized cosine basis
    mp.mp.dps = 20
    return dict(a=a, L=L, coeffs=c, lam=lam, lam2=float(Ev[idx[1]]), ns=ns, Gd=Gd)


# ---- tilted functional ----

def tau_grid(T=400.0, per=1500):
    edges = [0.0, 4.0, 12.0, 40.0, 120.0, T]
    ts, ws = [], []
    s, w = leggauss(per)
    for t0, t1 in zip(edges[:-1], edges[1:]):
        ts.append(t0 + (t1 - t0) * 0.5 * (s + 1.0))
        ws.append((t1 - t0) * 0.5 * w)
    return np.concatenate(ts), np.concatenate(ws)




def cos_exp_moment(j, a, z):
    """int_{-a}^a cos(j pi w/a) e^{z w} dw, z complex array-capable."""
    al = j * np.pi / a
    z = np.asarray(z, dtype=complex)
    with np.errstate(divide="ignore", invalid="ignore"):
        val = 2 * (-1) ** j * z * np.sinh(z * a) / (z * z + al * al)
    # z -> 0 with j = 0: limit 2a
    if j == 0:
        small = np.abs(z) < 1e-12
        val = np.where(small, 2 * a, val)
    return val


UGL = 300
_us, _uw = leggauss(UGL)
_us = 0.5 * (_us + 1.0)
_uw = 0.5 * _uw
WGL = 1200
_xs, _xw = leggauss(WGL)
_xs = 0.5 * (_xs + 1.0)
_xw = 0.5 * _xw


def eval_g(coeffs, a, w):
    g = np.zeros_like(w)
    mask = np.abs(w) < a
    for j in range(len(coeffs)):
        g[mask] += coeffs[j] * np.cos(j * np.pi * w[mask] / a)
    return g


def tilted_F(coeffs, a, ns, tau):
    """All three terms in w-space; the arch via the identity (255):
    arch(h) = k(0)||h||^2 + int_0^{2a} rho(u)(||h||^2 - A_h(u)) du + ||h||^2 int_{2a}^inf rho."""
    N = len(coeffs)
    L = 2 * a
    Mm = sum(coeffs[j] * cos_exp_moment(j, a, tau - 0.5).real for j in range(N))
    Mp = sum(coeffs[j] * cos_exp_moment(j, a, tau + 0.5).real for j in range(N))
    pole = 2 * Mm * Mp
    w = -a + 2 * a * _xs
    ww = 2 * a * _xw
    h = eval_g(coeffs, a, w) * np.exp(tau * w)
    norm2 = float(np.sum(ww * h * h))
    # autocorrelation of h at u-nodes u = L s^2 (kills the 1/u endpoint of rho)
    u = L * _us ** 2
    wu = _uw * 2 * L * _us
    energy = 0.0
    for uk, wk in zip(u, wu):
        hs = eval_g(coeffs, a, w + uk) * np.exp(tau * (w + uk))
        Au = float(np.sum(ww * h * hs))
        energy += wk * rho_np(uk) * (norm2 - Au)
    arch = K0f * norm2 + energy + norm2 * rho_tail(L)
    comb = 0.0
    for n in ns:
        un = float(np.log(n))
        hs = eval_g(coeffs, a, w + un) * np.exp(tau * (w + un))
        Au = float(np.sum(ww * h * hs))
        comb += 2 * (vonMangoldt(n) / np.sqrt(n)) * Au
    return dict(F=pole + arch - comb, pole=pole, arch=arch, comb=comb, norm2=norm2)


def raised_cosine_coeffs(N, a, p=4):
    """Least-squares cosine coefficients of cos(pi w/(2a))^p on [-a,a] (exact projection)."""
    w = -a + 2 * a * _s
    ww = 2 * a * _ws
    g = np.cos(np.pi * w / (2 * a)) ** p
    Gd = gram_diag(N, a)
    return np.array([np.sum(ww * g * np.cos(j * np.pi * w / a)) / Gd[j] for j in range(N)])


def curvature_table(coeffs, a, ns):
    taus = [0.0, 0.005, -0.005, 0.01, -0.01, 0.02, -0.02, 0.04, -0.04]
    vals = {t: tilted_F(coeffs, a, ns, t) for t in taus}
    F0 = vals[0.0]["F"]
    n2 = vals[0.0]["norm2"]
    even_dev = max(abs(vals[t]["F"] - vals[-t]["F"]) for t in (0.005, 0.01, 0.02, 0.04)) / n2
    d2 = {}
    for h in (0.005, 0.01, 0.02, 0.04):
        d2[h] = (vals[h]["F"] + vals[-h]["F"] - 2 * F0) / h ** 2
    rich = (4 * d2[0.005] - d2[0.01]) / 3
    return dict(F0=F0, norm2=n2, F0_over_norm2=F0 / n2, even_gate_reldev=even_dev,
                d2_by_h={str(h): v for h, v in d2.items()}, Fpp0=rich, Fpp0_over_norm2=rich / n2,
                parts_at_0={k: vals[0.0][k] for k in ("pole", "arch", "comb")},
                F_values={str(t): vals[t]["F"] for t in taus})


if __name__ == "__main__":
    t0 = time.time()
    N = 32
    rows = []
    for x in [2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0]:
        mzr = minimizer(x, N)
        a, ns = mzr["a"], mzr["ns"]
        tm = curvature_table(mzr["coeffs"], a, ns)
        tr = curvature_table(raised_cosine_coeffs(N, a), a, ns)
        row = dict(x=x, L=mzr["L"], lam_min=mzr["lam"], lam_2=mzr["lam2"], teeth=ns,
                   minimizer=tm, reference_p4=tr, elapsed_s=time.time() - t0)
        rows.append(row)
        out["rows"] = rows
        save()
        print(json.dumps(dict(x=x, lam=mzr["lam"], F0_over_n2=tm["F0_over_norm2"],
                              Fpp_min=tm["Fpp0_over_norm2"], even=tm["even_gate_reldev"],
                              Fpp_ref=tr["Fpp0_over_norm2"], F0ref=tr["F0_over_norm2"]), default=float), flush=True)
    out["elapsed_s"] = time.time() - t0
    save()
