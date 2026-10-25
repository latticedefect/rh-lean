"""
191_nearband_bound_check.py
Testing ArchIntegrability.nearBand_mirror_bound's ALREADY-PROVED explicit
bound: |near| <= (16/pi) * K * tau0 * sinh(L/4)^2, K = max|archKernel| on
[0, tau0]. Checking (a) K's actual numeric value, (b) how tight this bound
is against the TRUE near value at L=log(22026), and (c) whether combining
this bound with poleLower (already proved, EnvelopeDecomposition.lean)
and combPart_le's sharp upper bound (already proved) can certify
envelope_anchor's margin(log 22026) >= 3/10 claim -- using ONLY already-
proved Lean pieces' exact formulas, not ad hoc numbers. Numbers only.
Date 2026-07-07.
"""

import json, os, time
import math
import numpy as np
import mpmath as mp

LNPI = math.log(math.pi)
TAU0 = 6.289835988836902
mp.mp.dps = 30


def archKernel(tau):
    s = mp.mpc(0.25, 0.5 * tau)
    return float(mp.re(mp.digamma(s)) - LNPI)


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


# (a) K = max|archKernel| on [0, tau0]
taus_K = np.linspace(0.0, TAU0, 20000)
absK = np.array([abs(archKernel(t)) for t in taus_K])
K_max = float(np.max(absK))
K_argmax = float(taus_K[np.argmax(absK)])
print(f"K = max|archKernel| on [0,tau0] = {K_max!r} at tau={K_argmax!r}")

n0 = 22026
L = math.log(n0)
delta = min(L / 4, 0.15)
taperHalf = L / 2 - delta
poleLower = math.sinh(taperHalf) + taperHalf
pole_lower_sq2 = 2 * poleLower ** 2

# (b) the proved bound's actual value at this L
nearband_bound = (16 / math.pi) * K_max * TAU0 * math.sinh(L / 4) ** 2
print(f"L = {L!r}")
print(f"nearBand_mirror_bound's |near| bound = (16/pi)*K*tau0*sinh(L/4)^2 = {nearband_bound!r}")

# true near for comparison
x = math.exp(L)
N = int(x)
lam = sieve_lambda(N)
ns = np.nonzero(lam)[0]
logns = np.log(ns)
W = 20001
w = np.linspace(-L / 2, L / 2, W)
dw = w[1] - w[0]
g = np.cosh(w / 2) * beta_arr(w, L, delta)
taus_near = np.linspace(1e-4, TAU0, 4000)
ghat_near = np.array([np.trapezoid(g * np.cos(t * w), dx=dw) for t in taus_near])
kv_near = np.array([archKernel(t) for t in taus_near])
near_true = (1 / math.pi) * np.trapezoid(ghat_near ** 2 * kv_near, taus_near)
print(f"true near value = {near_true!r}")
print(f"nearband_bound looseness (bound - |true|) = {nearband_bound - abs(near_true)!r}")
print(f"bound is how many times the true value: {nearband_bound / abs(near_true)!r}")

# (c) combine: 2*poleLower^2 - nearband_bound  vs  2*comb_sharp_upper
comb_sharp_upper = float(np.sum(lam[ns] / np.sqrt(ns) *
    (np.sinh((L - logns) / 2) + (L - logns) / 2 * np.cosh(logns / 2))))
lhs_worst_case = pole_lower_sq2 - nearband_bound
rhs_worst_case = 2 * comb_sharp_upper
print()
print(f"2*poleLower^2 = {pole_lower_sq2!r}")
print(f"2*poleLower^2 - nearband_bound (worst-case smoothPart floor) = {lhs_worst_case!r}")
print(f"2*comb_sharp_upper (worst-case comb ceiling) = {rhs_worst_case!r}")
print(f"worst-case margin = {lhs_worst_case - rhs_worst_case!r}")
print(f"clears 3/10 via fully-proved-piece worst-case bounds: "
      f"{(lhs_worst_case - rhs_worst_case) >= 0.3}")

BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)
result = dict(script="191_nearband_bound_check", K_max=K_max, K_argmax=K_argmax, L=L,
              pole_lower_sq2=pole_lower_sq2, nearband_bound=nearband_bound,
              near_true=near_true, comb_sharp_upper=comb_sharp_upper,
              lhs_worst_case=lhs_worst_case, rhs_worst_case=rhs_worst_case,
              worst_case_margin=lhs_worst_case - rhs_worst_case,
              clears_0p3=bool((lhs_worst_case - rhs_worst_case) >= 0.3))
with open(os.path.join(OUTDIR, "191_nearband_bound_check.json"), "w") as f:
    json.dump(result, f, indent=1)
print("\nsaved -> _out/191_nearband_bound_check.json")
