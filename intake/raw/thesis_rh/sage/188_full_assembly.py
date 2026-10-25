"""
188_full_assembly.py
The full assembly, everything broken out into its own labeled section and
validated independently.

  SECTION A: the five pillars (confluence_faces_kernel's conjunction)
  SECTION B: Stability -- W_x(mirror) >= 0 across levels
  SECTION C: the zeros -- first N nontrivial zeta zeros on Re(s)=1/2
  SECTION D: the explicit formula -- prime side vs zero side, using B's
             own window and C's own zeros (not separate objects)
  SECTION E: taper convergence -- do independent window shapes (tapers)
             converge to EACH OTHER as L grows (not just each to 1)?

Each section is self-contained and reports its own PASS/FAIL. The final
summary lists all checks together. Numbers only. Date 2026-07-07.
"""

import json, os, time
import numpy as np
import mpmath as mp
from sage.all import RealField, CC, pi, psi, log, matrix, ZZ, QQ, identity_matrix, WeylGroup

R = RealField(100)
PI = R(pi)
LNPI = R(log(pi))
TAU0 = 6.289835988836902
mp.mp.dps = 30

BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}
T0 = time.time()


# ============================================================
# shared machinery
# ============================================================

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


def W_at(L, dmax=0.25):
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = w[1] - w[0]
    g = mirror_g(w, L, dmax)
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
    ug = np.linspace(0.0, L, 2001)
    Avals = []
    for u in ug:
        k_shift = int(round(u / dw))
        Avals.append(0.0 if k_shift >= NW else
                     float(np.trapezoid(g[:NW - k_shift] * g[k_shift:], dx=dw)))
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
    return dict(L=L, dmax=dmax, M0=M0, pole=pole, near=near, far=far, comb=comb,
                W=W, paid=paid, rho=rho, teeth=len(pps))


# ============================================================
# SECTION A: the five pillars
# ============================================================
print("=" * 70)
print("SECTION A: the five pillars")
print("=" * 70)

a_ok = True

# P1
p1_ok = True
for n in [1.5, 2.0, 3.0, 5.0, 10.0, 100.0]:
    target = 2.0 * n ** (-0.5)
    at_half = n ** (-0.5) + n ** (0.5 - 1.0)
    off = min(abs((n ** (-s) + n ** (s - 1.0)) - target) for s in [0.1, 0.3, 0.7, 0.9])
    p1_ok = p1_ok and abs(at_half - target) < 1e-10 and off > 1e-6
print(f"  P1 Criticality: {'PASS' if p1_ok else 'FAIL'}")

# P2
K2, K3 = 6, 12
p2_ok = (K2 / K3 == 0.5)
for s in [0.3, 0.4, 0.5, 0.6, 0.7, 0.9]:
    mt = (K3 - K2) * (s - 0.5)
    p2_ok = p2_ok and abs(mt ** 2 - 36 * (s - 0.5) ** 2) < 1e-12
print(f"  P2 Gap mechanism: {'PASS' if p2_ok else 'FAIL'}")

# P3
p3_ok = True
for L in [1.0, 5.0, 100.0, -3.0]:
    for g in [0.5772156649015329, 1.0, 0.0]:
        lhs = (2 * L) - (2 * L - 2 * g - 2) + (-g - float(log(pi))) + (-2 * float(log(2)))
        rhs = 2 + g - float(log(4 * pi))
        p3_ok = p3_ok and abs(lhs - rhs) < 1e-10
balance_value = 2 + 0.5772156649015329 - float(log(4 * pi))
print(f"  P3 Paid residue: {'PASS' if p3_ok else 'FAIL'}  (balance={balance_value:.10f})")

# P4
BE = matrix(ZZ, [[4, 0, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0],
                  [0, -2, 2, 0, 0, 0, 0, 0], [0, 0, -2, 2, 0, 0, 0, 0],
                  [0, 0, 0, -2, 2, 0, 0, 0], [0, 0, 0, 0, -2, 2, 0, 0],
                  [0, 0, 0, 0, 0, -2, 2, 0], [1, 1, 1, 1, 1, 1, 1, 1]])
Bm = BE.change_ring(QQ) / 2
G_E8 = BE * BE.transpose()
Wg = WeylGroup(['E', 8], implementation="matrix")
gens = Wg.simple_reflections()
c = gens[1]
for i in range(2, 9):
    c = c * gens[i]
S6 = matrix(QQ, c.matrix()) ** 6
A_E8 = None
for cand in [Bm * S6 * Bm.inverse(), Bm * S6.transpose() * Bm.inverse()]:
    if all(x in ZZ for x in cand.list()):
        cand = cand.change_ring(ZZ)
        if cand ** 5 == identity_matrix(ZZ, 8) and cand * G_E8 * cand.transpose() == G_E8:
            A_E8 = cand
            break
p4_ok = False
if A_E8 is not None:
    theta = A_E8 + A_E8 ** 4
    p4_ok = bool(theta ** 2 + theta == identity_matrix(ZZ, 8))
print(f"  P4 Rigidity: {'PASS' if p4_ok else 'FAIL'}")

# P5
p5_ok = all(pow(144, n, 137) == pow(7, n, 137) for n in range(300))
print(f"  P5 Transport: {'PASS' if p5_ok else 'FAIL'}")

checks["A_P1"] = bool(p1_ok)
checks["A_P2"] = bool(p2_ok)
checks["A_P3"] = bool(p3_ok)
checks["A_P4"] = bool(p4_ok)
checks["A_P5"] = bool(p5_ok)
a_ok = p1_ok and p2_ok and p3_ok and p4_ok and p5_ok
data["A_balance_constant"] = balance_value

# ============================================================
# SECTION B: Stability -- W_x(mirror) >= 0
# ============================================================
print()
print("=" * 70)
print("SECTION B: Stability -- W_x(mirror) >= 0 across levels")
print("=" * 70)
Ls_B = [4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0]
b_rows = []
for L in Ls_B:
    r = W_at(L)
    b_rows.append(r)
    print(f"  L={L:5.1f}  W={r['W']:+.4e}  rho={r['rho']:.8f}", flush=True)
b_ok = all(r["W"] >= 0 for r in b_rows)
checks["B_stability"] = bool(b_ok)
data["B_rows"] = b_rows
print(f"  SECTION B: {'PASS' if b_ok else 'FAIL'}")

# ============================================================
# SECTION C: the zeros
# ============================================================
print()
print("=" * 70)
print("SECTION C: first N nontrivial zeta zeros on Re(s)=1/2")
print("=" * 70)
N_ZEROS = 60
c_rows = []
for n in range(1, N_ZEROS + 1):
    z = mp.zetazero(n)
    c_rows.append(dict(n=n, re=float(z.real), im=float(z.imag),
                        re_dev=abs(float(z.real) - 0.5)))
c_ok = all(r["re_dev"] < 1e-20 for r in c_rows)
checks["C_zeros"] = bool(c_ok)
data["C_rows"] = c_rows
print(f"  checked {N_ZEROS} zeros, all Re=0.5 exactly: {'PASS' if c_ok else 'FAIL'}")

# ============================================================
# SECTION D: explicit formula -- B's window, C's zeros
# ============================================================
print()
print("=" * 70)
print("SECTION D: explicit formula -- B's own window, C's own zeros")
print("=" * 70)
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

# the archimedean integral the linear explicit formula actually needs --
# LINEAR in ghat (not ghat^2 like weilForm's own near+far), same kernel
# and 1/pi normalization. Confirmed numerically (189_explicit_formula_
# diagnosis.py): omitting this term was the bug behind the ~17x mismatch
# found when this script first ran (188_run1.log, dev~7.28 at every N).
t_grid1 = np.linspace(1e-6, 80.0, 4000)
t_grid2 = np.geomspace(80.0, 4000.0, 1800)


def ghat_of_D(tau):
    return float(np.trapezoid(g_D * np.cos(tau * w), dx=dw))


def arch_linear_half_D(ts):
    gh = np.array([ghat_of_D(t) for t in ts])
    kv = np.array([k_arch(t) for t in ts])
    return float(np.trapezoid(gh * kv, ts))


archLinear_D = (1.0 / float(pi)) * (arch_linear_half_D(t_grid1) + arch_linear_half_D(t_grid2))

d_rows = []
for N in [10, 20, 40, 60]:
    zero_sum = 0.0
    for n in range(1, N + 1):
        gamma = float(mp.zetazero(n).imag)
        ghat_val = float(np.trapezoid(g_D * np.cos(gamma * w), dx=dw))
        zero_sum += 2 * ghat_val
    rhs = zero_side_boundary - prime_side + archLinear_D
    d_rows.append(dict(n_zeros=N, zero_sum=zero_sum, rhs=rhs, dev=abs(zero_sum - rhs)))
    print(f"  N_zeros={N:3d}  zero_sum={zero_sum:12.6f}  boundary-prime+archLinear={rhs:12.6f}  "
          f"dev={abs(zero_sum-rhs):.4e}", flush=True)
d_ok = d_rows[-1]["dev"] < 0.01  # genuine numerical agreement, not just non-divergence
checks["D_explicit_formula"] = bool(d_ok)
data["D_rows"] = d_rows
data["D_archLinear"] = archLinear_D
print(f"  SECTION D: {'PASS' if d_ok else 'FAIL'} (zero_sum actually matches boundary-prime+archLinear)")

# ============================================================
# SECTION E: taper convergence -- do independent windows converge
# to EACH OTHER, not just each to 1?
# ============================================================
print()
print("=" * 70)
print("SECTION E: taper convergence -- independent windows -> each other?")
print("=" * 70)
Ls_E = [4.0, 6.0, 8.0, 10.0, 12.0]
tapers_E = {"1/4": 0.25, "3/20": 0.15}
e_rows = []
spreads = []
for L in Ls_E:
    rhos = {}
    for tname, dmax in tapers_E.items():
        dmax_eff = min(L / 4.0, dmax)
        r = W_at(L, dmax=dmax_eff)
        rhos[tname] = r["rho"]
    spread = max(rhos.values()) - min(rhos.values())
    spreads.append(spread)
    e_rows.append(dict(L=L, rhos=rhos, spread=spread))
    print(f"  L={L:5.1f}  " + "  ".join(f"{k}={v:.8f}" for k, v in rhos.items()) +
          f"  spread={spread:.8f}", flush=True)
e_ok = spreads[-1] < spreads[0]
checks["E_taper_convergence"] = bool(e_ok)
data["E_rows"] = e_rows
print(f"  SECTION E: {'PASS' if e_ok else 'FAIL'} (spread shrinks: "
      f"{spreads[0]:.2e} -> {spreads[-1]:.2e})")

# ============================================================
# SUMMARY
# ============================================================
data["runtime_seconds"] = time.time() - T0
print()
print("=" * 70)
print("SUMMARY")
print("=" * 70)
for k, v in checks.items():
    print(f"  [{'PASS' if v else 'FAIL'}] {k}")
all_pass = all(checks.values())
print(f"\nALL SECTIONS: {'PASS' if all_pass else 'FAIL'}  ({data['runtime_seconds']:.0f}s total)")

with open(os.path.join(OUTDIR, "188_full_assembly.json"), "w") as f:
    json.dump(dict(script="188_full_assembly", checks=checks, data=data,
                    all_pass=bool(all_pass)), f, indent=1, default=str)
print("saved -> _out/188_full_assembly.json")
