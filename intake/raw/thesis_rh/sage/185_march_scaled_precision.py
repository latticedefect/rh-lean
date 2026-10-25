"""
185_march_scaled_precision.py
Marching forward from 184: same W_x(mirror) = pole+near+far-2*comb, but with
grid resolution SCALED to L (dw and d_tau both shrink as L grows) instead of
184's fixed 8001-point grid -- testing whether 184's non-monotone rho
(L=14,16 showing LARGER deviation from 1 than L=10,12) is a real feature or
a precision artifact from a fixed grid spread over a growing domain.
Same digamma/RealField as every other proven script in this family.
Numbers only. Date 2026-07-07.
"""

import json, os, time
import numpy as np
from sage.all import RealField, CC, pi, psi, log

R = RealField(100)
PI = R(pi)
LNPI = R(log(pi))
TAU0 = 6.289835988836902


def k_arch(tau):
    s = CC(0.25, 0.5 * tau)
    return float(R(psi(s).real()) - LNPI)


def smooth_transition(t):
    t = np.clip(np.asarray(t, dtype=float), 0.0, 1.0)
    out = np.zeros_like(t)
    inner = (t > 0) & (t < 1)
    ti = t[inner]
    a = np.exp(-1.0 / ti)
    b = np.exp(-1.0 / (1.0 - ti))
    out[inner] = a / (a + b)
    out[t >= 1] = 1.0
    return out


def beta_arr(w, L):
    delta = min(L / 4.0, 0.25)
    r_in, r_out = L / 2.0 - delta, L / 2.0
    aw = np.abs(w)
    return np.where(aw >= r_out, 0.0, smooth_transition((r_out - aw) / (r_out - r_in)))


def mirror_g(w, L):
    return np.cosh(w / 2.0) * beta_arr(w, L)


def sieve_prime_powers(N):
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
    ns = np.nonzero(lam)[0]
    return [(int(n), float(lam[n])) for n in ns]


def W_at_scaled(L):
    # grid density scales with L: keep dw and the tau-step roughly constant
    # (not the point COUNT), so resolution doesn't degrade as L grows.
    NW = max(8001, int(600 * L))
    if NW % 2 == 0:
        NW += 1
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = w[1] - w[0]
    g = mirror_g(w, L)
    M0 = float(np.trapezoid(g * np.exp(-w / 2.0), dx=dw))
    pole = 2.0 * M0 ** 2

    n_near = max(1601, int(250 * TAU0))
    t_near = np.linspace(1e-6, TAU0, n_near)
    n_far1 = max(3200, int(40 * 80.0))
    t_far1 = np.linspace(TAU0, 80.0, n_far1)
    t_far2 = np.geomspace(80.0, 4000.0, 1800)

    def band(ts):
        gh = np.array([np.trapezoid(g * np.cos(t * w), dx=dw) for t in ts])
        kv = np.array([k_arch(t) for t in ts])
        return float(np.trapezoid(gh * gh * kv, ts))

    near = (1.0 / float(pi)) * band(t_near)
    far = (1.0 / float(pi)) * (band(t_far1) + band(t_far2))

    x = float(np.exp(L))
    pps = sieve_prime_powers(x)
    ug = np.linspace(0.0, L, max(2001, int(150 * L)))
    Avals = []
    for u in ug:
        k_shift = int(round(u / dw))
        if k_shift >= NW:
            Avals.append(0.0)
        else:
            Avals.append(float(np.trapezoid(g[:NW - k_shift] * g[k_shift:], dx=dw)))
    Avals = np.array(Avals)
    logns = np.array([float(np.log(n)) for n, _ in pps])
    lams = np.array([lam for _, lam in pps])
    ns_arr = np.array([n for n, _ in pps], dtype=float)
    Aatlogn = np.interp(logns, ug, Avals, right=0.0)
    mask = logns < L
    comb = float(np.sum(lams[mask] / np.sqrt(ns_arr[mask]) * Aatlogn[mask]))

    W = pole + near + far - 2.0 * comb
    paid = pole + near + far
    rho = 2.0 * comb / paid if paid != 0 else None
    return dict(L=L, NW=NW, M0=M0, pole=pole, near=near, far=far, comb=comb, W=W,
                paid=paid, rho=rho, teeth=len(pps))


BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

T0 = time.time()
Ls = [4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0]  # capped at 20:
# e^20 =~ 4.85e8 already needs a ~3.9GB sieve array; e^24 =~ 2.6e10 needs
# ~200GB+ and would crash, not just run slow.
rows = []
print(f"{'L':>6} {'NW':>7} {'pole+near+far':>16} {'2comb':>16} {'rho':>14} {'W':>14}")
for L in Ls:
    r = W_at_scaled(L)
    rows.append(r)
    print(f"{r['L']:>6.1f} {r['NW']:>7} {r['paid']:>16.4f} {2*r['comb']:>16.4f} "
          f"{r['rho']:>14.10f} {r['W']:>+14.4e}", flush=True)

with open(os.path.join(OUTDIR, "185_march_scaled_precision.json"), "w") as f:
    json.dump(dict(script="185_march_scaled_precision", rows=rows,
                    runtime_seconds=time.time() - T0), f, indent=1)
print(f"\nsaved -> _out/185_march_scaled_precision.json ({time.time()-T0:.0f}s)")
