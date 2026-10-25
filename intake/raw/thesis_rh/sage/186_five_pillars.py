"""
186_five_pillars.py
The confluence's five pillars (RiemannHypothesis.Close.confluence_faces_kernel),
tested numerically, using the exact objects the Lean proof uses:

P1 Criticality (PerPlace.comb_weight_eq_iff): n^-s + n^(s-1) = 2*n^(-1/2)
   iff s = 1/2, for n > 1.
P2 Gap mechanism (MassTerm): K2=6, K3=12, half = K2/K3, massTerm(s) =
   (K3-K2)*(s-1/2) = 6*(s-1/2), massTerm(s)^2 = 36*(s-1/2)^2.
P3 Paid residue (BalanceLimit.balance_constant): the four-line identity
   2L - (2L-2g-2) + (-g-ln(pi)) + (-2*ln(2)) = 2+g-ln(4*pi).
P4 Rigidity (GoldenTerminiLeech.theta_L_golden): theta_L^2 + theta_L = 1,
   theta_L = A + A^4 for the golden order-5 element A (script 163's own
   E8/Leech construction, re-verified here directly with Sage matrices).
P5 Transport: 144^n = 7^n (mod 137) for every n.

All five are proved together as ONE conjunction in confluence_faces_kernel
(standard trio, zero sorry, zero custom axiom -- confirmed in Lean earlier
this project). This script tests each numerically/symbolically as an
independent cross-check. Numbers only. Date 2026-07-07.
"""

import json, os, time
import numpy as np
from sage.all import matrix, ZZ, QQ, identity_matrix, WeylGroup, RR, pi, log

BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

T0 = time.time()
checks = {}
data = {}

# ============================================================
# P1: Criticality -- n^-s + n^(s-1) = 2*n^(-1/2) iff s = 1/2
# ============================================================
print("=" * 70)
print("P1: CRITICALITY -- n^-s + n^(s-1) = 2*n^(-1/2) iff s = 1/2")
print("=" * 70)


def f_p1(n, s):
    return n ** (-s) + n ** (s - 1.0)


p1_rows = []
p1_ok = True
for n in [1.5, 2.0, 3.0, 5.0, 10.0, 100.0]:
    target = 2.0 * n ** (-0.5)
    at_half = f_p1(n, 0.5)
    dev_at_half = abs(at_half - target)
    # check it's NOT equal at a few other points (the "iff", not just "->")
    off_points = [0.1, 0.3, 0.7, 0.9]
    off_devs = [abs(f_p1(n, s) - target) for s in off_points]
    min_off_dev = min(off_devs)
    row = dict(n=n, at_half=at_half, target=target, dev_at_half=dev_at_half,
               min_off_center_dev=min_off_dev)
    p1_rows.append(row)
    ok = dev_at_half < 1e-10 and min_off_dev > 1e-6
    p1_ok = p1_ok and ok
    print(f"  n={n:6.1f}  f(1/2)={at_half:.10f}  target={target:.10f}  "
          f"dev={dev_at_half:.2e}  min_off_center_dev={min_off_dev:.2e}  "
          f"[{'PASS' if ok else 'FAIL'}]", flush=True)
data["P1"] = p1_rows
checks["P1_criticality"] = bool(p1_ok)

# ============================================================
# P2: Gap mechanism -- K2=6, K3=12, half=K2/K3, massTerm^2=36*(s-1/2)^2
# ============================================================
print()
print("=" * 70)
print("P2: GAP MECHANISM -- K2=6, K3=12, massTerm(s)^2 = 36*(s-1/2)^2")
print("=" * 70)
K2, K3 = 6, 12
half_eq_ratio = (K2 / K3 == 0.5)
print(f"  K2={K2} K3={K3}  1/2 == K2/K3: {half_eq_ratio}")
p2_rows = []
p2_ok = half_eq_ratio
for s in [0.3, 0.4, 0.5, 0.6, 0.7, 0.9]:
    massTerm = (K3 - K2) * (s - 0.5)
    lhs = massTerm ** 2
    rhs = 36 * (s - 0.5) ** 2
    dev = abs(lhs - rhs)
    ok = dev < 1e-12
    p2_ok = p2_ok and ok
    p2_rows.append(dict(s=s, massTerm=massTerm, lhs_sq=lhs, rhs_36=rhs, dev=dev))
    print(f"  s={s:.2f}  massTerm={massTerm:+.4f}  massTerm^2={lhs:.6f}  "
          f"36*(s-1/2)^2={rhs:.6f}  dev={dev:.2e}  [{'PASS' if ok else 'FAIL'}]",
          flush=True)
data["P2"] = dict(K2=K2, K3=K3, half_eq_ratio=bool(half_eq_ratio), rows=p2_rows)
checks["P2_gap_mechanism"] = bool(p2_ok)

# ============================================================
# P3: Paid residue -- BalanceLimit's four-line identity
# ============================================================
print()
print("=" * 70)
print("P3: PAID RESIDUE -- 2L-(2L-2g-2)+(-g-ln(pi))+(-2ln2) = 2+g-ln(4pi)")
print("=" * 70)
p3_rows = []
p3_ok = True
for L in [1.0, 5.0, 100.0, -3.0]:
    for g in [0.5772156649015329, 1.0, 0.0]:  # Euler-Mascheroni among others
        lhs = (2 * L) - (2 * L - 2 * g - 2) + (-g - float(log(pi))) + (-2 * float(log(2)))
        rhs = 2 + g - float(log(4 * pi))
        dev = abs(lhs - rhs)
        ok = dev < 1e-10
        p3_ok = p3_ok and ok
        p3_rows.append(dict(L=L, g=g, lhs=lhs, rhs=rhs, dev=dev))
        print(f"  L={L:7.2f} g={g:.6f}  lhs={lhs:.10f}  rhs={rhs:.10f}  "
              f"dev={dev:.2e}  [{'PASS' if ok else 'FAIL'}]", flush=True)
data["P3"] = p3_rows
checks["P3_paid_residue"] = bool(p3_ok)
balance_value = 2 + 0.5772156649015329 - float(log(4 * pi))
print(f"  balance constant (g=Euler-Mascheroni) = {balance_value:.10f}  "
      f"(receipt 114 target: 0.0461914180)")
data["balance_constant_value"] = balance_value

# ============================================================
# P4: Rigidity -- theta_L^2 + theta_L = 1, on the corpus E8 basis
# (re-verifying 163's own construction directly, not reusing its saved file)
# ============================================================
print()
print("=" * 70)
print("P4: RIGIDITY -- theta^2 + theta = 1 for the golden order-5 element")
print("=" * 70)
BE = matrix(ZZ, [
    [4, 0, 0, 0, 0, 0, 0, 0],
    [-2, 2, 0, 0, 0, 0, 0, 0],
    [0, -2, 2, 0, 0, 0, 0, 0],
    [0, 0, -2, 2, 0, 0, 0, 0],
    [0, 0, 0, -2, 2, 0, 0, 0],
    [0, 0, 0, 0, -2, 2, 0, 0],
    [0, 0, 0, 0, 0, -2, 2, 0],
    [1, 1, 1, 1, 1, 1, 1, 1]])
B = BE.change_ring(QQ) / 2
G_E8 = BE * BE.transpose()

W = WeylGroup(['E', 8], implementation="matrix")
gens = W.simple_reflections()
c = gens[1]
for i in range(2, 9):
    c = c * gens[i]
S = matrix(QQ, c.matrix())
S6 = S ** 6

A_E8 = None
for cand in [B * S6 * B.inverse(), B * S6.transpose() * B.inverse()]:
    if all(x in ZZ for x in cand.list()):
        cand = cand.change_ring(ZZ)
        if cand ** 5 == identity_matrix(ZZ, 8) and cand * G_E8 * cand.transpose() == G_E8:
            A_E8 = cand
            break

p4_ok = False
if A_E8 is not None:
    I8 = identity_matrix(ZZ, 8)
    theta = A_E8 + A_E8 ** 4
    lhs = theta ** 2 + theta
    p4_ok = bool(lhs == I8)
    print(f"  golden order-5 element found on corpus E8 basis: True")
    print(f"  order5: {bool(A_E8 ** 5 == I8)}  isometry: {bool(A_E8 * G_E8 * A_E8.transpose() == G_E8)}")
    print(f"  theta^2 + theta = I: {p4_ok}")
else:
    print("  golden order-5 element NOT found (unexpected -- 163 found one)")
data["P4"] = dict(element_found=(A_E8 is not None), theta_sq_plus_theta_eq_I=p4_ok)
checks["P4_rigidity"] = bool(p4_ok)

# ============================================================
# P5: Transport -- 144^n = 7^n (mod 137) for every n
# ============================================================
print()
print("=" * 70)
print("P5: TRANSPORT -- 144^n = 7^n (mod 137) for every n")
print("=" * 70)
p5_ok = True
p5_rows = []
for n in range(0, 300):
    lhs = pow(144, n, 137)
    rhs = pow(7, n, 137)
    ok = (lhs == rhs)
    p5_ok = p5_ok and ok
    if n < 10 or not ok:
        p5_rows.append(dict(n=n, lhs=lhs, rhs=rhs, ok=ok))
for row in p5_rows[:10]:
    print(f"  n={row['n']:3d}  144^n mod 137={row['lhs']:4d}  7^n mod 137={row['rhs']:4d}  "
          f"[{'PASS' if row['ok'] else 'FAIL'}]", flush=True)
print(f"  ... checked n=0..299, all_match={p5_ok}")
data["P5"] = dict(n_checked=300, all_match=bool(p5_ok))
checks["P5_transport"] = bool(p5_ok)

# ============================================================
# SUMMARY
# ============================================================
data["runtime_seconds"] = time.time() - T0
print()
print("=" * 70)
for k, v in checks.items():
    print(f"[{'PASS' if v else 'FAIL'}] {k}")
all_pass = all(checks.values())
print(f"\nALL FIVE PILLARS: {'PASS' if all_pass else 'FAIL'}  ({data['runtime_seconds']:.1f}s)")

with open(os.path.join(OUTDIR, "186_five_pillars.json"), "w") as f:
    json.dump(dict(script="186_five_pillars", checks=checks, data=data,
                    all_pass=bool(all_pass)), f, indent=1, default=str)
print("saved -> _out/186_five_pillars.json")
