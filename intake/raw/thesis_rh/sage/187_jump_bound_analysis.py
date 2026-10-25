"""
187_jump_bound_analysis.py
The tough part: margin(L) = pole(L)+near(L)+far(L)-2*comb(L) is NOT smooth in
L -- it has jump discontinuities each time L crosses log(n) for a prime
power n entering/leaving the window (171's own dense grid, re-examined,
shows margin swinging wildly over DeltaL=0.25, e.g. taper 3/20: 0.763 at
L=8.75 -> 0.429 at L=9.00 -> 1.248 at L=9.25). Eventual positivity isn't
about a smooth monotone trend -- it's about whether the JUMPS stay bounded
relative to the growing pole term. This script zooms into a fine L-grid
(step 0.01, much finer than 171's 0.25) around a few log(n) crossings to
directly resolve individual jumps and measure jump_size / pole(L).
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


def W_at(L):
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = w[1] - w[0]
    g = mirror_g(w, L)
    M0 = float(np.trapezoid(g * np.exp(-w / 2.0), dx=dw))
    pole = 2.0 * M0 ** 2

    t_near = np.linspace(1e-6, TAU0, 1601)
    t_far1 = np.linspace(TAU0, 80.0, 3200)
    t_far2 = np.geomspace(80.0, 4000.0, 1800)

    def band(ts):
        gh = np.array([np.trapezoid(g * np.cos(t * w), dx=dw) for t in ts])
        kv = np.array([k_arch(t) for t in ts])
        return float(np.trapezoid(gh * gh * kv, ts))

    near = (1.0 / float(pi)) * band(t_near)
    far = (1.0 / float(pi)) * (band(t_far1) + band(t_far2))

    x = float(np.exp(L))
    pps = sieve_prime_powers(x)
    comb = 0.0
    for n, lam in pps:
        t = float(np.log(n))
        if t >= L:
            continue
        wg = np.linspace(-L / 2.0, L / 2.0 - t, 2001)
        A = float(np.trapezoid(mirror_g(wg, L) * mirror_g(wg + t, L),
                                dx=(wg[1] - wg[0])))
        comb += lam / np.sqrt(float(n)) * A

    margin = pole + near + far - 2.0 * comb
    return dict(L=L, pole=pole, near=near, far=far, comb=comb, margin=margin,
                teeth=len(pps))


BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

T0 = time.time()

# fine grid around L=9 (where 171 showed a big swing: 0.429 at 9.00 to
# 1.248 at 9.25) -- step 0.01, 40x finer than 171's 0.25
Ls_fine = [8.7 + 0.01 * i for i in range(61)]  # 8.70 .. 9.30
rows = []
print(f"{'L':>7} {'pole':>12} {'margin':>12} {'jump_from_prev':>16} "
      f"{'jump/pole':>12} {'teeth':>7}")
prev_margin = None
prev_pole = None
for L in Ls_fine:
    r = W_at(L)
    jump = None if prev_margin is None else (r['margin'] - prev_margin)
    jump_over_pole = None if jump is None else (jump / r['pole'])
    r['jump_from_prev'] = jump
    r['jump_over_pole'] = jump_over_pole
    rows.append(r)
    js = f"{jump:+.6f}" if jump is not None else "      --"
    jop = f"{jump_over_pole:+.8f}" if jump_over_pole is not None else "        --"
    print(f"{L:>7.2f} {r['pole']:>12.4f} {r['margin']:>12.6f} {js:>16} {jop:>12} "
          f"{r['teeth']:>7}", flush=True)
    prev_margin = r['margin']
    prev_pole = r['pole']

max_jump_over_pole = max(abs(r['jump_over_pole']) for r in rows if r['jump_over_pole'] is not None)
print(f"\nmax |jump/pole| over this fine grid: {max_jump_over_pole:.6f}")

with open(os.path.join(OUTDIR, "187_jump_bound_analysis.json"), "w") as f:
    json.dump(dict(script="187_jump_bound_analysis", rows=rows,
                    max_jump_over_pole=max_jump_over_pole,
                    runtime_seconds=time.time() - T0), f, indent=1)
print(f"saved -> _out/187_jump_bound_analysis.json ({time.time()-T0:.0f}s)")
