"""
80_invariance_membership.sage
The decisive experiment for Lemma A1 via the Invariance Proposition:
(1)-(5): dilation group unitary [classical] + theta sector invariant under
prime dilations [EXACT identity, 79] + primes dense in R_+^x [classical] +
closed-subspace/dense-subgroup lemma + Stone  =>  the restricted generator is
self-adjoint on the sector V. Remaining question, computed here: does the BBM
eigenproblem live INSIDE V?
  A  gates: V_mult prime-dilation closure (the exact identity, finite-span
     version); V_add integer-translation closure (by construction).
  B  memberships: psi_z(x) = -zeta_H(z, x+1) at z = 1/2 + i*gamma_1
     (psi(0) = -zeta(z) ~ 0): ||P_V psi|| / ||psi|| for V_mult (dilation
     sector) and V_add (periodization sector).
  C  dilation leakage of V_add at non-integer lambda (is the additive sector
     dilation-invariant, or is the BBM Delta-dressing the repair?).
OUTPUT: data only. Date 2026-07-01.
"""
import numpy as np
import mpmath as mp
import json, os
mp.mp.dps = 20

try: BASE = os.path.dirname(os.path.abspath(__file__))
except NameError: BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}; data = {}

X = 60.0; NG = 4000
x = np.linspace(0.02, X, NG); dx = x[1] - x[0]

def orth(basis):
    A = np.array(basis).T
    Q, R = np.linalg.qr(A * np.sqrt(dx))
    keep = np.abs(np.diag(R)) > 1e-10 * np.max(np.abs(np.diag(R)))
    return Q[:, keep] / np.sqrt(dx)

def proj_ratio(Q, v):
    c = (Q * np.sqrt(dx)).T @ (v * np.sqrt(dx))
    return float(np.linalg.norm(c) / (np.linalg.norm(v * np.sqrt(dx)) + 1e-300))

# V_mult: E(f)(x) = x^{1/2} sum f(n x), Gaussian f at log-spaced scales
def E_mult(a, w):
    tot = np.zeros_like(x)
    for n in range(1, 500):
        tot += np.exp(-(((n * x) - a) / w) ** 2)
    return np.sqrt(x) * tot
mult_basis = [E_mult(a, a / 2.5) for a in np.geomspace(0.5, 25, 28)]
Qm = orth(mult_basis)

# V_add: P(g)(x) = sum g(x + n), Gaussian g
def P_add(c, w):
    tot = np.zeros_like(x)
    for n in range(1, 500):
        tot += np.exp(-(((x + n) - c) / w) ** 2)
    return tot
add_basis = [P_add(c, max(c / 3.0, 0.7)) for c in np.geomspace(1.2, 40, 28)]
Qa = orth(add_basis)
data['dims'] = [int(Qm.shape[1]), int(Qa.shape[1])]

def dilate(v, lam):
    return np.interp(lam * x, x, v, left=0.0, right=0.0)

# A: gates
gate_m = max(1 - proj_ratio(Qm, dilate(b, 2.0)) for b in mult_basis[:6])
sh = np.interp(x + 1.0, x, add_basis[3], left=0.0, right=0.0)
gate_a = 1 - proj_ratio(Qa, sh)
data['gate_mult_prime_dilation_leak'] = float(gate_m)
data['gate_add_translation_leak'] = float(gate_a)
checks['A1 V_mult closed under dilation by q=2 (leak < 0.05, finite span)'] = bool(gate_m < 0.05)
checks['A2 V_add closed under integer translation (leak < 0.05)'] = bool(gate_a < 0.05)

# B: memberships of the BBM eigenfunction at gamma_1
z = mp.mpc('0.5', '14.134725141734693')
psi = np.array([complex(-mp.zeta(z, xi + 1)) for xi in x])
data['psi0_abs'] = float(abs(complex(-mp.zeta(z, 1))))
memb = {}
for name, Q in [('mult', Qm), ('add', Qa)]:
    r_re = proj_ratio(Q, psi.real); r_im = proj_ratio(Q, psi.imag)
    memb[name] = {'re': r_re, 'im': r_im}
data['membership'] = memb
checks['B  psi(0) = -zeta(1/2 + i gamma_1) ~ 0 (< 1e-9)'] = bool(data['psi0_abs'] < 1e-9)

# C: dilation leakage of V_add (non-integer lambda)
leaks = {}
for lam in [1.3, 2.0]:
    l = max(1 - proj_ratio(Qa, dilate(b, lam)) for b in add_basis[:6])
    leaks[str(lam)] = float(l)
data['add_dilation_leak'] = leaks

print("=" * 74)
print(" 80_invariance_membership -- where does the BBM eigenproblem live?")
print("=" * 74)
for k, v in checks.items(): print("  [%s] %s" % ("PASS" if v else "FAIL", k))
print("-" * 74)
print("  dims (mult, add):", data['dims'])
print("  gates: mult prime-dilation leak %.3e | add translation leak %.3e" % (gate_m, gate_a))
print("  |psi(0)| =", data['psi0_abs'])
print("  membership of psi in V_mult: re %.4f  im %.4f" % (memb['mult']['re'], memb['mult']['im']))
print("  membership of psi in V_add : re %.4f  im %.4f" % (memb['add']['re'], memb['add']['im']))
print("  V_add dilation leakage:", leaks)
with open(os.path.join(OUTDIR, "80_invariance_membership.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()}, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/80_invariance_membership.json")
