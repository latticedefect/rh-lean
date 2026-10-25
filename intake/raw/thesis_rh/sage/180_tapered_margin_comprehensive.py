"""180: comprehensive, fresh test of the TAPERED mirror-mode margin (the
actual PaymentRegimes.mirrorMargin_large target -- NOT the sharp-carrier
reduction 175/177 test). margin(L) = 2*M0^2 + (1/pi)*int_{(0,inf)} ghat^2*k
- 2*comb, mirror mode g(w) = cosh(w/2)*beta(w), cos^2 edge taper delta =
min(L/4, dmax). k(tau) = Re digamma(1/4 + i*tau/2) - ln(pi). Tests the
EVENTUAL claim (exists L1, forall L >= L1, margin(L) >= 0) directly: a dense
L-grid from 2 to 24, two tapers, plus rho(L) = 2*comb/(pole+arch) trend.
Numbers only. Date 2026-07-07."""

import json, math, os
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


def margin_at(L, delta, W=20001):
    x = math.exp(L)
    N = int(x)
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    logns = np.log(ns)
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
    return dict(L=L, delta=delta, M0=float(M0), pole=float(pole), arch=float(arch),
                comb=float(comb), margin=float(margin), paid=float(paid), rho=float(rho))


try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

Ls = [2.0 + 0.5 * i for i in range(45)]  # 2.0 .. 24.0, step 0.5
results = []
print(f"{'L':>6} {'taper':>6} {'pole':>12} {'arch':>10} {'comb':>12} "
      f"{'margin':>12} {'rho':>10}")
for L in Ls:
    for tname, delta in [("3/20", min(L / 4, 0.15)), ("1/L", 1.0 / L)]:
        row = margin_at(L, delta)
        row["taper"] = tname
        results.append(row)
        print(f"{L:6.1f} {tname:>6} {row['pole']:12.4f} {row['arch']:10.4f} "
              f"{row['comb']:12.4f} {row['margin']:12.4f} {row['rho']:10.5f}")

# eventual-positivity check per taper: first L at/after which margin stays >= 0
# for ALL subsequent tested L (a necessary condition for the eventual claim)
report = {}
for tname in ["3/20", "1/L"]:
    rows_t = [r for r in results if r["taper"] == tname]
    rows_t.sort(key=lambda r: r["L"])
    neg_Ls = [r["L"] for r in rows_t if r["margin"] < 0]
    # find smallest L0 such that all L >= L0 in the tested grid have margin >= 0
    L0 = None
    for i in range(len(rows_t)):
        if all(rows_t[j]["margin"] >= 0 for j in range(i, len(rows_t))):
            L0 = rows_t[i]["L"]
            break
    report[tname] = dict(negative_Ls=neg_Ls, eventual_L0_on_grid=L0,
                          rho_first=rows_t[0]["rho"], rho_last=rows_t[-1]["rho"],
                          margin_first=rows_t[0]["margin"], margin_last=rows_t[-1]["margin"])
    print(f"\ntaper={tname}: negative at L={neg_Ls}, eventual L0 (on this grid) = {L0}, "
          f"rho {rows_t[0]['rho']:.5f} -> {rows_t[-1]['rho']:.5f}")

with open(os.path.join(OUTDIR, "180_tapered_margin_comprehensive.json"), "w") as f:
    json.dump(dict(script="180_tapered_margin_comprehensive", rows=results,
                    eventual_report=report), f, indent=1)
print("\nsaved -> _out/180_tapered_margin_comprehensive.json")
