"""
189_explicit_formula_diagnosis.py
Diagnosing 188 Section D's ~17x mismatch: the windowed LINEAR explicit
formula I built had zero_side_boundary (2*M0(g)) and prime_side (the comb
sum), but NO archimedean integral term at all. weilForm itself (the
QUADRATIC/positivity version) has near+far = (1/pi)*int ghat(tau)^2*k(tau)
dtau. The LINEAR explicit formula (applied to g directly, not to g's
autocorrelation) needs its OWN archimedean term -- linear in ghat, not
ghat^2: archLinear = (1/(2*pi)) * int ghat(tau)*k(tau) dtau (over all real
tau, both signs, matching the zero-sum's +gamma/-gamma pairing).
Testing directly: does zero_sum = zero_side_boundary - prime_side -
archLinear (or some sign variant) actually match, unlike 188's boundary-
prime-only version? Numbers only. Date 2026-07-07.
"""

import json, os, time
import numpy as np
import mpmath as mp
from sage.all import RealField, CC, pi, psi, log

R = RealField(100)
PI = R(pi)
LNPI = R(log(pi))
mp.mp.dps = 30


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


def beta_arr(w, L, dmax=0.25):
    delta = min(L / 4.0, dmax)
    r_in, r_out = L / 2.0 - delta, L / 2.0
    aw = np.abs(w)
    return np.where(aw >= r_out, 0.0, smooth_transition((r_out - aw) / (r_out - r_in)))


def mirror_g(w, L, dmax=0.25):
    return np.cosh(w / 2.0) * beta_arr(w, L, dmax)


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


L_D = 10.0
NW = 8001
w = np.linspace(-L_D / 2.0, L_D / 2.0, NW)
dw = w[1] - w[0]
g_D = mirror_g(w, L_D)
M0_D = float(np.trapezoid(g_D * np.exp(-w / 2.0), dx=dw))
zero_side_boundary = 2.0 * M0_D
x_D = float(np.exp(L_D))
pps_D = sieve_prime_powers(x_D)
prime_side = sum(lam / np.sqrt(float(n)) * 2.0 * float(mirror_g(np.array([np.log(n)]), L_D)[0])
                  for n, lam in pps_D if np.log(n) < L_D)

print(f"L={L_D}  M0={M0_D:.6f}  zero_side_boundary(2*M0)={zero_side_boundary:.6f}  "
      f"prime_side={prime_side:.6f}")
print(f"boundary - prime = {zero_side_boundary - prime_side:.6f}  "
      f"(188's rhs, no archimedean term)")

# the missing archimedean integral, LINEAR in ghat (not ghat^2):
# archLinear = (1/pi) * int_0^inf ghat(tau)*k(tau) dtau  (factor tested
# both as 1/pi and 1/(2pi) below since convention is exactly what's
# being diagnosed)
t_grid1 = np.linspace(1e-6, 80.0, 4000)
t_grid2 = np.geomspace(80.0, 4000.0, 1800)


def ghat_of(tau):
    return float(np.trapezoid(g_D * np.cos(tau * w), dx=dw))


def arch_linear_half(ts):
    gh = np.array([ghat_of(t) for t in ts])
    kv = np.array([k_arch(t) for t in ts])
    return float(np.trapezoid(gh * kv, ts))


archLin_0_to_80 = arch_linear_half(t_grid1)
archLin_80_to_4000 = arch_linear_half(t_grid2)
archLin_total_onesided = archLin_0_to_80 + archLin_80_to_4000
print(f"\narchLinear (0..4000, one-sided tau>0) = {archLin_total_onesided:.6f}")

for label, factor in [("1/pi", 1.0 / float(pi)), ("1/(2pi)", 1.0 / (2 * float(pi))),
                       ("2/pi", 2.0 / float(pi)), ("1", 1.0)]:
    archLin = factor * archLin_total_onesided
    rhs_plus = zero_side_boundary - prime_side + archLin
    rhs_minus = zero_side_boundary - prime_side - archLin
    print(f"  factor={label:>8}  archLin={archLin:12.6f}  "
          f"boundary-prime+archLin={rhs_plus:12.6f}  "
          f"boundary-prime-archLin={rhs_minus:12.6f}")

print(f"\ntarget (true zero_sum from 188, N=60): 0.462404")

BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)
with open(os.path.join(OUTDIR, "189_explicit_formula_diagnosis.json"), "w") as f:
    json.dump(dict(script="189_explicit_formula_diagnosis", L=L_D, M0=M0_D,
                    zero_side_boundary=zero_side_boundary, prime_side=prime_side,
                    archLin_total_onesided=archLin_total_onesided,
                    target_zero_sum_N60=0.462404), f, indent=1)
print("saved -> _out/189_explicit_formula_diagnosis.json")
