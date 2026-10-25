"""
205_weil_comb_orbit_channels.sage — 2026-07-11

The Weil form's comb at the mirror windows, split by orbit channel:
parabolic teeth (perfect squares n = m^2, the KH H(0)/zeta(-1) channel)
vs non-square teeth. Windows and autocorrelation as in 175b (tapered
mirror carrier, 3/20 taper); gate vs 180b cells where present.
Output: _out/205_weil_comb_orbit_channels.json
"""
import json, os, math
import numpy as np

OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
CELLDIR = os.path.join(OUTDIR, "180b_cells")
PIf = float(pi)


def delta_of(L):
    return min(L / 4.0, 0.15)


def g_np(w, L, delta):
    rIn = L / 2 - delta
    rOut = L / 2
    a = np.abs(w)
    out = np.cosh(w / 2)
    tap = np.ones_like(w)
    mid = (a > rIn) & (a < rOut)
    tap[a >= rOut] = 0.0
    tap[mid] = np.cos(PIf / 2 * (a[mid] - rIn) / delta) ** 2
    return out * tap


def autocorr_grid(L, delta, hw=2e-4):
    w = np.arange(-L / 2, L / 2 + hw, hw)
    gw = g_np(w, L, delta)
    ug = np.arange(0.0, L + 5 * hw, 20 * hw)
    A = np.empty_like(ug)
    for i, u in enumerate(ug):
        gshift = g_np(w + u, L, delta)
        A[i] = np.trapz(gw * gshift, dx=hw)
    return ug, A


def sieve_lambda(N):
    N = int(N)
    lam = np.zeros(N + 1)
    is_comp = np.zeros(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if not is_comp[p]:
            lp = float(np.log(p))
            pk = p
            while pk <= N:
                lam[pk] = lp
                pk *= p
            is_comp[p * p::p] = True
    return lam


rows = []
for Lf in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0]:
    L = float(Lf)
    delta = delta_of(L)
    ug, A = autocorr_grid(L, delta)
    x = float(np.exp(L))
    lam = sieve_lambda(x)
    ns = np.nonzero(lam)[0]
    ns = ns[ns >= 2]
    us = np.log(ns.astype(float))
    keep = us < L
    ns, us = ns[keep], us[keep]
    Avals = np.interp(us, ug, A)
    terms = lam[ns] / np.sqrt(ns.astype(float)) * Avals
    sq_mask = np.array([int(math.isqrt(int(n))) ** 2 == int(n) for n in ns])
    comb = float(np.sum(terms))
    comb_sq = float(np.sum(terms[sq_mask]))
    comb_nonsq = float(np.sum(terms[~sq_mask]))
    row = {"L": L, "n_teeth": int(len(ns)),
           "n_square_teeth": int(sq_mask.sum()),
           "comb": comb, "comb_square": comb_sq,
           "comb_nonsquare": comb_nonsq,
           "split_gate_dev": abs(comb - comb_sq - comb_nonsq),
           "sq_over_total": comb_sq / comb if comb != 0 else None,
           "comb_over_expL2": comb / float(np.exp(L / 2)),
           "sq_over_L": comb_sq / L}
    cellname = "L%04.1f_3-20.json" % Lf
    cellpath = os.path.join(CELLDIR, cellname)
    if os.path.exists(cellpath):
        with open(cellpath) as fh:
            cell = json.load(fh)
        row["gate_dev_vs_180b"] = abs(comb - cell["comb"]) / abs(cell["comb"])
        row["margin_cell"] = cell["margin"]
    rows.append(row)
    print({k: (round(v, 6) if isinstance(v, float) else v)
           for k, v in row.items()})

with open(os.path.join(OUTDIR, "205_weil_comb_orbit_channels.json"),
          "w") as fh:
    json.dump({"rows": rows}, fh, indent=1)
print("saved")
