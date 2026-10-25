"""
190_anchor_bound_check.py
Checking whether envelope_anchor_of_bounds's approach (poleLower(L) as the
pole floor, combPart_le's SHARP closed-form upper bound as the comb
ceiling, near restricted to (0,tau0]) can actually certify margin(log
22026) >= 3/10 -- or whether the bound is genuinely too loose, as a
rushed inline check suggested (without verifying it wasn't just a sloppy
substitution). Computes combPart_le's ACTUAL sharp bound explicitly (not
a stand-in from the true comb value), plus poleLower's exact looseness
relative to the true pole. Numbers only. Date 2026-07-07.
"""

import json, os, time
import math
import numpy as np
import mpmath as mp

LNPI = math.log(math.pi)
TAU0 = 6.289835988836902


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


n0 = 22026
L = math.log(n0)
delta = min(L / 4, 0.15)
taperHalf = L / 2 - delta
poleLower = math.sinh(taperHalf) + taperHalf
pole_lower_sq2 = 2 * poleLower ** 2

x = math.exp(L)
N = int(x)
lam = sieve_lambda(N)
ns = np.nonzero(lam)[0]
logns = np.log(ns)
W = 20001
w = np.linspace(-L / 2, L / 2, W)
dw = w[1] - w[0]
g = np.cosh(w / 2) * beta_arr(w, L, delta)
M0 = np.trapezoid(g * np.exp(-w / 2), dx=dw)
pole_true = 2 * M0 ** 2

# true comb (real, tapered autocorrelation)
ug = np.linspace(0.0, L, 2001)
A = np.array([np.trapezoid(g[:W - int(round(u / dw))] * g[int(round(u / dw)):], dx=dw)
              if int(round(u / dw)) < W else 0.0 for u in ug])
Alogn = np.interp(logns, ug, A, right=0.0)
comb_true = float(np.sum(lam[ns] / np.sqrt(ns) * Alogn))

# combPart_le's ACTUAL sharp closed-form upper bound -- NOT a stand-in.
# sum of Lambda(n)/sqrt(n) * [sinh((L-log n)/2) + (L-log n)/2 * cosh(log n /2)]
sharp_terms = (np.sinh((L - logns) / 2) + (L - logns) / 2 * np.cosh(logns / 2))
comb_sharp_upper = float(np.sum(lam[ns] / np.sqrt(ns) * sharp_terms))

# near, Ioc(0, tau0] only
taus_near = np.linspace(1e-4, TAU0, 4000)
ghat_near = np.array([np.trapezoid(g * np.cos(t * w), dx=dw) for t in taus_near])
kv_near = k_arch_grid(taus_near)
near = (1 / math.pi) * np.trapezoid(ghat_near ** 2 * kv_near, taus_near)

print(f"L = {L!r}")
print(f"poleLower = {poleLower!r}, 2*poleLower^2 = {pole_lower_sq2!r}")
print(f"pole_true (2*M0^2) = {pole_true!r}")
print(f"pole looseness (pole_true - 2*poleLower^2) = {pole_true - pole_lower_sq2!r}")
print(f"near (Ioc 0,tau0 only) = {near!r}")
print(f"comb_true = {comb_true!r}, 2*comb_true = {2*comb_true!r}")
print(f"comb_sharp_upper (combPart_le's actual bound) = {comb_sharp_upper!r}, "
      f"2*comb_sharp_upper = {2*comb_sharp_upper!r}")
print(f"comb looseness (comb_sharp_upper - comb_true) = {comb_sharp_upper - comb_true!r}")

lhs_reduced = pole_lower_sq2 + near
rhs_reduced = 2 * comb_sharp_upper
margin_via_reduced_bounds = lhs_reduced - rhs_reduced
print()
print(f"reduced LHS (2*poleLower^2 + near) = {lhs_reduced!r}")
print(f"reduced RHS (2*comb_sharp_upper) = {rhs_reduced!r}")
print(f"margin via reduced bounds (LHS - RHS) = {margin_via_reduced_bounds!r}")
print(f"clears 3/10 via these bounds: {margin_via_reduced_bounds >= 0.3}")
print()
print(f"true margin (for comparison, computed with real pole/near/comb) = "
      f"{pole_true + near - 2*comb_true!r}")

BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)
result = dict(script="190_anchor_bound_check", L=L, poleLower=poleLower,
              pole_lower_sq2=pole_lower_sq2, pole_true=pole_true, near=near,
              comb_true=comb_true, comb_sharp_upper=comb_sharp_upper,
              margin_via_reduced_bounds=margin_via_reduced_bounds,
              clears_0p3=bool(margin_via_reduced_bounds >= 0.3),
              true_margin=pole_true + near - 2 * comb_true)
with open(os.path.join(OUTDIR, "190_anchor_bound_check.json"), "w") as f:
    json.dump(result, f, indent=1)
print("\nsaved -> _out/190_anchor_bound_check.json")
