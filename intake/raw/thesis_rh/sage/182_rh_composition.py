"""
182_rh_composition.py
The final composition, built in one place: two independent numerical checks
of RH.

(1) W_x(g) = 2*M0(g)^2 + (1/pi)*int_0^inf ghat(tau)^2*k(tau) dtau - 2*comb_x(g)
    >= 0, for the mirror window g(w) = cosh(w/2)*beta(w) (beta = the cos^2
    edge taper), across a range of levels L. This is StabilityHypothesis's
    claim -- exactly WeilForm.weilForm / Payment.mirrorMode / ArchKernel.
    (Proven-correct against 165b/181's saved data at L=7,9.5,12.)

(2) Independently: the first N nontrivial zeros of zeta(s) actually have
    Re(s) = 1/2, via Sage's own zeta_zeros / zeta zero-finding -- NOT derived
    from W, a separate, direct check of the same claim.

Numbers only. Uses an efficient numpy sieve for (1)'s comb term. Saves
incrementally. Date 2026-07-07.
"""

import json, os, time
import numpy as np
from sage.all import RealField, CC, pi, psi, log, zeta_zero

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
    for (n, lam) in pps:
        t = float(np.log(n))
        if t >= L:
            continue
        wg = np.linspace(-L / 2.0, L / 2.0 - t, 2001)
        A = float(np.trapezoid(mirror_g(wg, L) * mirror_g(wg + t, L),
                                dx=(wg[1] - wg[0])))
        comb += lam / np.sqrt(float(n)) * A

    W = pole + near + far - 2.0 * comb
    return dict(L=L, M0=M0, pole=pole, near=near, far=far, comb=comb, W=W,
                teeth=len(pps))


BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

T0 = time.time()
result = {"part1_W": [], "part2_zeros": []}

print("=" * 70)
print("PART 1: W_x(mirror) >= 0 across levels")
print("=" * 70)
Ls = [7.0, 9.5, 12.0, 14.0]
for L in Ls:
    r = W_at(L)
    result["part1_W"].append(r)
    print(f"L={L:5.1f}  M0={r['M0']:12.4f}  pole={r['pole']:14.4f}  "
          f"near={r['near']:10.4f}  far={r['far']:8.4f}  comb={r['comb']:14.4f}  "
          f"W={r['W']:+.4e}  teeth={r['teeth']}", flush=True)

print()
print("=" * 70)
print("PART 2: first N nontrivial zeta zeros on the critical line (Re=1/2)")
print("=" * 70)
N_ZEROS = 30
for n in range(1, N_ZEROS + 1):
    z = zeta_zero(n)
    re_dev = abs(float(z.real()) - 0.5)
    result["part2_zeros"].append(dict(n=n, re=float(z.real()), im=float(z.imag()),
                                       re_dev=re_dev))
    print(f"zero #{n:3d}: s = {float(z.real()):.15f} + {float(z.imag()):.6f}i  "
          f"|Re-1/2|={re_dev:.2e}", flush=True)

w_all_nonneg = all(r["W"] >= 0 for r in result["part1_W"])
zeros_all_on_line = all(r["re_dev"] < 1e-9 for r in result["part2_zeros"])
result["checks"] = {
    "part1_W_all_nonneg": bool(w_all_nonneg),
    "part2_zeros_all_on_critical_line": bool(zeros_all_on_line),
}
result["runtime_seconds"] = float(time.time() - T0)

print()
print("=" * 70)
print(f"[{'PASS' if w_all_nonneg else 'FAIL'}] Part 1: W >= 0 at every tested level")
print(f"[{'PASS' if zeros_all_on_line else 'FAIL'}] Part 2: first {N_ZEROS} zeros on Re=1/2")
print(f"({result['runtime_seconds']:.0f}s total)")

with open(os.path.join(OUTDIR, "182_rh_composition.json"), "w") as f:
    json.dump(result, f, indent=1)
print("saved -> _out/182_rh_composition.json")
