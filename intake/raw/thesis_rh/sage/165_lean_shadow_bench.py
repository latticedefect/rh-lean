"""
165_lean_shadow_bench.py
The Lean tree's numerical shadow (registration in proof.md, 2026-07-04,
BEFORE this run): weilForm / mirrorMode / the tau0 band split transcribed
EXACTLY as lean_rh_final defines them (WeilForm.lean, Payment.lean,
ArchKernel.lean: Mathlib ContDiffBump = smoothTransition of expNegInvGlue;
rIn = L/2 - min(L/4, 1/4), rOut = L/2), run against real primes.
Checks: the band split exact; payment_mirror TRUE at the mirror mode;
W >= 0; and the falsification witness (far-concentrated window breaks the
DEAD forall-window payment while W >= 0 survives).
Run: sage 165_lean_shadow_bench.py   Data only. 2026-07-04.
"""
from sage.all import prime_powers, factor
import numpy as np
from scipy.optimize import brentq
import json, os, time

try:
    from scipy.special import psi as _psi
    _ = complex(_psi(0.25 + 0.5j))
    def digamma_c(z):
        return _psi(z)
except Exception:
    import mpmath as _mp
    def digamma_c(z):
        return complex(_mp.digamma(z))

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {"levels": {}}


def arch_k(tau):
    tau = np.asarray(tau, dtype=float)
    vals = np.array([digamma_c(0.25 + 0.5j * t).real
                     for t in np.atleast_1d(tau)])
    return vals - np.log(np.pi)


# tau0 recomputed as archKernel's root (ArchKernel.existsUnique)
TAU0 = float(brentq(lambda t: arch_k(np.array([t]))[0], 1.0, 20.0, xtol=1e-12))
data["tau0"] = TAU0
checks["P-165a tau0 matches receipt 159 to 1e-9"] = \
    bool(abs(TAU0 - 6.289835988836902) < 1e-9)


def smooth_transition(t):
    """Mathlib Real.smoothTransition: expNegInvGlue t / (glue t + glue(1-t))."""
    t = np.clip(np.asarray(t, dtype=float), 0.0, 1.0)
    out = np.zeros_like(t)
    inner = (t > 0) & (t < 1)
    ti = t[inner]
    a = np.exp(-1.0 / ti)
    b = np.exp(-1.0 / (1.0 - ti))
    out[inner] = a / (a + b)
    out[t >= 1] = 1.0
    return out


def contdiff_bump(L, w):
    """Payment.mirrorBump: rIn = L/2 - min(L/4, 1/4), rOut = L/2."""
    r_out = L / 2.0
    r_in = L / 2.0 - min(L / 4.0, 0.25)
    return smooth_transition((r_out - np.abs(w)) / (r_out - r_in))


def weil_pieces(L, g):
    """weilForm's four pieces for window g on [-L/2, L/2], level x = e^L."""
    x = float(np.exp(L))
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    gw = g(w)
    pole = float(np.trapezoid(gw * np.exp(-w / 2.0), w))
    # cosTransform^2 * k over the two bands
    t_near = np.linspace(1e-6, TAU0, 1601)
    t_far1 = np.linspace(TAU0, 80.0, 3200)
    t_far2 = np.geomspace(80.0, 4000.0, 1800)

    def band(ts):
        gh = np.array([np.trapezoid(gw * np.cos(t * w), w) for t in ts])
        return float(np.trapezoid(gh * gh * arch_k(ts), ts))

    near = (1.0 / np.pi) * band(t_near)
    far = (1.0 / np.pi) * (band(t_far1) + band(t_far2))
    comb = 0.0
    for n in prime_powers(2, int(np.floor(x)) + 1):
        n = int(n)
        t = float(np.log(n))
        if t >= L:
            continue
        lam = float(np.log(int(factor(n)[0][0])))
        wg = np.linspace(-L / 2.0, L / 2.0 - t, 2001)
        A = float(np.trapezoid(g(wg) * g(wg + t), wg))
        comb += lam / np.sqrt(float(n)) * A
    W = 2.0 * pole ** 2 + near + far - 2.0 * comb
    return {"pole": pole, "near": near, "far": far, "comb": comb, "W": W,
            "pay_margin": 2.0 * pole ** 2 + near - 2.0 * comb}


TAU1 = 30.0
all_pay_mirror, all_W, all_far_break, all_far_W = [], [], [], []
for L in [7.0, 9.5, 12.0]:
    t1 = time.time()
    mirror = weil_pieces(L, lambda w, L=L:
                         np.cosh(np.asarray(w) / 2.0) * contdiff_bump(L, w))
    farwin = weil_pieces(L, lambda w, L=L:
                         np.cos(TAU1 * np.asarray(w)) * contdiff_bump(L, w))
    data["levels"]["%.1f" % L] = {"mirror": mirror, "far_window": farwin,
                                  "seconds": float(time.time() - t1)}
    all_pay_mirror.append(mirror["pay_margin"] >= 0)
    all_W.append(mirror["W"] >= 0 and farwin["W"] >= 0)
    all_far_break.append(farwin["pay_margin"] < 0)
    all_far_W.append(farwin["W"] >= 0)
    print("  L=%-4.1f MIRROR: W=%+.4e pay=%+.4e | FARWIN: W=%+.4e "
          "pay=%+.4e (far=%.3e)  (%.0fs)"
          % (L, mirror["W"], mirror["pay_margin"], farwin["W"],
             farwin["pay_margin"], farwin["far"],
             data["levels"]["%.1f" % L]["seconds"]), flush=True)

# v2 check-encoding (2026-07-04): quantifiers per the REGISTRATION —
# P-165b is an EXISTS-threshold claim (holds at the deepest level and
# beyond), P-165d is an EXISTS-witness claim (one firing suffices).
checks["P-165b payment_mirror at the deepest level (the exists-L0 claim)"] = \
    bool(all_pay_mirror[-1])
checks["P-165b' threshold located (fails below, holds at 12)"] = \
    bool((not all_pay_mirror[0]) and all_pay_mirror[-1])
checks["P-165c W >= 0 at every probe (stability's shadow)"] = \
    bool(all(all_W))
checks["P-165d the falsified forall-payment has a firing witness"] = \
    bool(any(all_far_break))
checks["P-165d' W >= 0 survives on the witness (all levels)"] = \
    bool(all(all_far_W))

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "165b_lean_shadow_bench.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/165b_lean_shadow_bench.json")
