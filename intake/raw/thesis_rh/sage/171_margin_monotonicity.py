"""171: margin monotonicity instrument -- dense L-grid, two tapers.
Registered 2026-07-05 (F2 instrument, proof.md). Adds margin-prime by FD. margin(L) =
2*M0^2 + (1/pi)*int_{(0,inf)} ghat^2 k - 2*comb (FULL arch integral);
ratio rho(L) = 2*comb / (2*M0^2 + (1/pi)*int ghat^2 k). Tapers
delta = min(L/4, dmax), dmax in {1/4, 3/20} and delta = 1/L.
k(tau) = Re digamma(1/4 + i tau/2) - ln pi. Raw to _out/."""

import json, math
import numpy as np
import mpmath as mp

LNPI = math.log(math.pi)

def k_arch_grid(taus):
    return np.array([float(mp.re(mp.digamma(mp.mpf(1)/4 + mp.mpc(0, t)/2))) - LNPI
                     for t in taus])

def beta_arr(w, L, delta):
    rIn, rOut = L/2 - delta, L/2
    a = np.abs(w)
    out = np.zeros_like(a)
    out[a <= rIn] = 1.0
    tz = (a > rIn) & (a < rOut)
    out[tz] = np.cos(np.pi/2 * (a[tz] - rIn)/delta)**2
    return out

def sieve_lambda(N):
    lam = np.zeros(N+1)
    is_comp = np.zeros(N+1, bool)
    for p in range(2, N+1):
        if not is_comp[p]:
            lp = math.log(p)
            pk = p
            while pk <= N:
                lam[pk] = lp
                pk *= p
            is_comp[p*p::p] = True
    return lam

results = []
for L in [3.0 + 0.25*i for i in range(41)]:
    x = math.exp(L)
    N = int(x)
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    logns = np.log(ns)
    for tname, delta in [("3/20", min(L/4, 0.15)), ("1/L", 1.0/L)]:
        W = 20001
        w = np.linspace(-L/2, L/2, W)
        dw = w[1] - w[0]
        g = np.cosh(w/2) * beta_arr(w, L, delta)
        M0 = np.trapezoid(g * np.exp(-w/2), dx=dw)
        pole = 2 * M0**2
        # autocorr on grid of u then interpolate
        ug = np.linspace(0.0, L, 2001)
        A = np.array([np.trapezoid(g[:W - int(round(u/dw))] * g[int(round(u/dw)):], dx=dw)
                      if int(round(u/dw)) < W else 0.0 for u in ug])
        Alogn = np.interp(logns, ug, A, right=0.0)
        comb = float(np.sum(lam[ns] / np.sqrt(ns) * Alogn))
        # arch integral: ghat on tau grid; tail estimated
        taus = np.concatenate([np.linspace(1e-4, 20, 4000), np.linspace(20, 300, 3000)])
        ghat = np.array([np.trapezoid(g * np.cos(t*w), dx=dw) for t in taus])
        kv = k_arch_grid(taus)
        arch = (1/math.pi) * np.trapezoid(ghat**2 * kv, taus)
        margin = pole + arch - 2*comb
        paid = pole + arch
        rho = 2*comb / paid if paid != 0 else float('nan')
        row = dict(L=L, taper=tname, delta=delta, M0=float(M0), pole=float(pole),
                   arch=float(arch), comb=float(comb), margin=float(margin), rho=float(rho))
        results.append(row)
        print(f"L={L:5.1f} taper={tname:5s} d={delta:6.4f} pole={pole:14.4f} "
              f"arch={arch:13.4f} comb={comb:13.4f} margin={margin:12.4f} rho={rho:8.5f}")

with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/171_margin_monotonicity.json", "w") as f:
    json.dump(dict(script="171_margin_monotonicity", rows=results), f, indent=1)
print("done")
