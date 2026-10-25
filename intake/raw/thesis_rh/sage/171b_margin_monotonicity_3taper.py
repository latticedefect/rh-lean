"""171b: margin monotonicity, THREE tapers (extending 171's own method).
171 built only two tapers (3/20, 1/L) despite the "resonance" analysis
needing three (matching 170's set: 1/4, 3/20, 1/L) to do the pairwise/
joint-spread comparison properly. Same method as 171 exactly: dense
L-grid (step 0.25, L=3..13), FULL arch integral (near+far combined, not
split), same digamma kernel. Adds the "1/4" taper alongside 171's "3/20"
and "1/L". Raw to _out/. Date 2026-07-07."""

import json, math
import numpy as np
import mpmath as mp

LNPI = math.log(math.pi)


def k_arch_grid(taus):
    return np.array([float(mp.re(mp.digamma(mp.mpf(1) / 4 + mp.mpc(0, t) / 2))) - LNPI
                     for t in taus])


def beta_arr(w, L, delta):
    rIn, rOut = L / 2 - delta, L / 2
    a = np.abs(w)
    out = np.zeros_like(a)
    out[a <= rIn] = 1.0
    tz = (a > rIn) & (a < rOut)
    out[tz] = np.cos(np.pi / 2 * (a[tz] - rIn) / delta) ** 2
    return out


def sieve_lambda(N):
    lam = np.zeros(N + 1)
    is_comp = np.zeros(N + 1, bool)
    for p in range(2, N + 1):
        if not is_comp[p]:
            lp = math.log(p)
            pk = p
            while pk <= N:
                lam[pk] = lp
                pk *= p
            is_comp[p * p::p] = True
    return lam


results = []
for L in [3.0 + 0.25 * i for i in range(41)]:
    x = math.exp(L)
    N = int(x)
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    logns = np.log(ns)
    for tname, delta in [("1/4", min(L / 4, 0.25)), ("3/20", min(L / 4, 0.15)),
                          ("1/L", 1.0 / L)]:
        W = 20001
        w = np.linspace(-L / 2, L / 2, W)
        dw = w[1] - w[0]
        g = np.cosh(w / 2) * beta_arr(w, L, delta)
        M0 = np.trapezoid(g * np.exp(-w / 2), dx=dw)
        pole = 2 * M0 ** 2
        ug = np.linspace(0.0, L, 2001)
        A = np.array([np.trapezoid(g[:W - int(round(u / dw))] * g[int(round(u / dw)):], dx=dw)
                      if int(round(u / dw)) < W else 0.0 for u in ug])
        Alogn = np.interp(logns, ug, A, right=0.0)
        comb = float(np.sum(lam[ns] / np.sqrt(ns) * Alogn))
        taus = np.concatenate([np.linspace(1e-4, 20, 4000), np.linspace(20, 300, 3000)])
        ghat = np.array([np.trapezoid(g * np.cos(t * w), dx=dw) for t in taus])
        kv = k_arch_grid(taus)
        arch = (1 / math.pi) * np.trapezoid(ghat ** 2 * kv, taus)
        margin = pole + arch - 2 * comb
        paid = pole + arch
        rho = 2 * comb / paid if paid != 0 else float('nan')
        row = dict(L=L, taper=tname, delta=delta, M0=float(M0), pole=float(pole),
                   arch=float(arch), comb=float(comb), margin=float(margin), rho=float(rho))
        results.append(row)
        print(f"L={L:5.1f} taper={tname:5s} d={delta:6.4f} pole={pole:14.4f} "
              f"arch={arch:13.4f} comb={comb:13.4f} margin={margin:12.4f} rho={rho:8.5f}",
              flush=True)

with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/171b_margin_monotonicity_3taper.json", "w") as f:
    json.dump(dict(script="171b_margin_monotonicity_3taper", rows=results), f, indent=1)
print("done")
