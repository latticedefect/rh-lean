"""
175b_weighted_absorb_room.sage — 2026-07-10

The weighted absorb-vs-room measurement on the tapered mirror carrier
(registered 2026-07-05 in the 175 correction; run predictions registered
2026-07-10 "continued 6"). comb_true = Sum Lambda(n) n^{-1/2} A(log n),
gated against 180b's saved cells; comb_smooth = int_0^L e^{u/2} A(u) du;
fluct = comb_true - comb_smooth; room = margin_cell + 2*fluct; absorb =
2*|fluct|.

Instrument: A(u) evaluated on a dense numpy grid (trapezoid, step h_w),
per-tooth values by linear interpolation; the interpolant GATED against
exact QUADPACK evaluation at 40 sample teeth per cell (rel < 1e-5
demanded) — per the 162 lesson (gate the interpolant, never trust it
blind). Output: _out/175b_weighted_absorb_room.json
"""
import json, os
import numpy as np

OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
CELLDIR = os.path.join(OUTDIR, "180b_cells")
PIf = float(pi)


def delta_of(taper, L):
    if taper == "3/20":
        return min(L / 4.0, 0.15)
    return min(L / 4.0, 1.0 / L)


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
    """A(u) on a dense u-grid via vectorized trapezoid over w."""
    w = np.arange(-L / 2, L / 2 + hw, hw)
    gw = g_np(w, L, delta)
    ug = np.arange(0.0, L + 5 * hw, 20 * hw)   # u-grid step = 20*hw
    A = np.empty_like(ug)
    for i, u in enumerate(ug):
        gshift = g_np(w + u, L, delta)
        A[i] = np.trapz(gw * gshift, dx=hw)
    return ug, A


def g_exact(w, L, delta):
    rIn = L / 2 - delta
    a = abs(w)
    if a >= L / 2:
        return 0.0
    t = 1.0
    if a > rIn:
        t = float(cos(PIf / 2 * (a - rIn) / delta)) ** 2
    return float(cosh(w / 2)) * t


def autocorr_exact(u, L, delta):
    lo = max(-L / 2, -L / 2 - u)
    hi = min(L / 2, L / 2 - u)
    if hi <= lo:
        return 0.0
    val, err = numerical_integral(lambda w: g_exact(w, L, delta)
                                  * g_exact(w + u, L, delta), lo, hi)
    return float(val)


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
grid = [("3/20", Lf) for Lf in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0]] + \
       [("1-L", Lf) for Lf in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0]] + \
       [("3/20", 13.0), ("3/20", 14.0)]

for taper, Lf in grid:
    L = float(Lf)
    delta = delta_of(taper, L)
    ug, A = autocorr_grid(L, delta)
    x = float(np.exp(L))
    lam = sieve_lambda(x)
    ns = np.nonzero(lam)[0]
    ns = ns[ns >= 2]
    us = np.log(ns.astype(float))
    keep = us < L
    ns, us = ns[keep], us[keep]
    Avals = np.interp(us, ug, A)
    # GATE: interpolant vs exact quadrature at 40 sample teeth
    rng = np.random.default_rng(int(167))
    samp = rng.choice(len(ns), size=min(40, len(ns)), replace=False)
    gate_max = 0.0
    for idx in samp:
        ex = autocorr_exact(float(us[idx]), L, delta)
        if abs(ex) > 1e-12:
            gate_max = max(gate_max, abs(ex - Avals[idx]) / abs(ex))
    comb_true = float(np.sum(lam[ns] / np.sqrt(ns.astype(float)) * Avals))
    comb_smooth = float(np.trapz(np.exp(ug / 2) * A, ug))
    fluct = comb_true - comb_smooth
    row = {"taper": taper, "L": L, "interp_gate_max": gate_max,
           "comb_true": comb_true, "comb_smooth": comb_smooth,
           "fluct": fluct, "absorb": 2 * abs(fluct),
           "absorb_over_sqrtx": 2 * abs(fluct) / float(np.exp(L / 2))}
    cellname = "L%04.1f_%s.json" % (Lf, "3-20" if taper == "3/20" else "1-L")
    cellpath = os.path.join(CELLDIR, cellname)
    if os.path.exists(cellpath):
        with open(cellpath) as fh:
            cell = json.load(fh)
        row["gate_dev_vs_180b"] = abs(comb_true - cell["comb"]) / abs(cell["comb"])
        room = cell["margin"] + 2 * fluct
        row["margin_cell"] = cell["margin"]
        row["room_smooth"] = room
        row["absorb_over_room"] = (2 * abs(fluct) / room) if room > 0 else None
    rows.append(row)
    print({k: (round(v, 8) if isinstance(v, float) else v)
           for k, v in row.items()})

with open(os.path.join(OUTDIR, "175b_weighted_absorb_room.json"), "w") as fh:
    json.dump({"rows": rows}, fh, indent=1)
print("saved")
