"""
All six quark masses from the complex-time partition function.
2026-06-25

u: t = iπ/6 (2.9%)
d: t = 1/2 + iπ/4 (0.64%)
c: t = 2 (2.65%)

Now find s, b, t — they should have framework-valued complex times too.
Use ALL four transition operators ΔL at q₁→q₂ = {2→3, 3→5, 5→7, 7→11}.
"""

import math
import cmath
from sage.all import *

m_e = 0.51099895
phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
Bmod = BrandtModule(167)
I15 = matrix.identity(QQ, 15)

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0), ('b', 4180.0), ('t', 172570.0)]

# Build ΔL for each transition
transitions = {}
for q1, q2 in [(2, 3), (3, 5), (5, 7), (7, 11)]:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1)
    eigs = sorted([float(e) for e in DL.eigenvalues()], reverse=True)
    transitions[(q1, q2)] = eigs

def Z_complex(eigs, t_complex):
    return sum(cmath.exp(-t_complex * mu) for mu in eigs)

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("SYSTEMATIC SCAN: ALL QUARKS AT FRAMEWORK COMPLEX TIMES")
print("Scanning t = a + ib with a, b from framework-valued grid")
print("on ALL four transition operators")
print("=" * 80)

# Framework real parts
reals = [0, 1.0/12, 1.0/7, 1.0/6, 1.0/5, 1.0/4, 1.0/3,
         ln_phi, 1.0/2, 2.0/3, 5.0/6, 1.0, ln_phi*2,
         3.0/2, 2.0, ln_phi*3, 3.0, 4.0, 5.0]

# Framework imaginary parts (as multiples of π)
imag_fracs = [0, 1.0/15, 1.0/13, 1.0/12, 1.0/11, 1.0/7, 1.0/6,
              1.0/5, 1.0/4, 1.0/3, 5.0/12, 1.0/2,
              7.0/12, 2.0/3, 3.0/4, 5.0/6, 1.0]

# Real part labels
def label_real(a):
    if abs(a) < 0.001: return "0"
    if abs(a - 1.0/12) < 0.001: return "1/12"
    if abs(a - 1.0/7) < 0.001: return "1/b"
    if abs(a - 1.0/6) < 0.001: return "1/Z_B"
    if abs(a - 1.0/5) < 0.001: return "1/S"
    if abs(a - 1.0/4) < 0.001: return "1/σ₁"
    if abs(a - 1.0/3) < 0.001: return "1/n_c"
    if abs(a - ln_phi) < 0.001: return "ln(φ)"
    if abs(a - 1.0/2) < 0.001: return "1/2"
    if abs(a - 2.0/3) < 0.001: return "2/3"
    if abs(a - 5.0/6) < 0.001: return "5/6"
    if abs(a - 1.0) < 0.001: return "1"
    if abs(a - 2*ln_phi) < 0.001: return "2ln(φ)"
    if abs(a - 3.0/2) < 0.001: return "3/2"
    if abs(a - 2.0) < 0.001: return "q=2"
    if abs(a - 3*ln_phi) < 0.001: return "3ln(φ)"
    if abs(a - 3.0) < 0.001: return "3"
    if abs(a - 4.0) < 0.001: return "4"
    if abs(a - 5.0) < 0.001: return "5"
    return f"{a:.4f}"

def label_imag(b_frac):
    if abs(b_frac) < 0.001: return "0"
    if abs(b_frac - 1.0/15) < 0.001: return "π/15"
    if abs(b_frac - 1.0/13) < 0.001: return "π/13"
    if abs(b_frac - 1.0/12) < 0.001: return "π/12"
    if abs(b_frac - 1.0/11) < 0.001: return "π/11"
    if abs(b_frac - 1.0/7) < 0.001: return "π/b"
    if abs(b_frac - 1.0/6) < 0.001: return "π/Z_B"
    if abs(b_frac - 1.0/5) < 0.001: return "π/S"
    if abs(b_frac - 1.0/4) < 0.001: return "π/σ₁"
    if abs(b_frac - 1.0/3) < 0.001: return "π/n_c"
    if abs(b_frac - 5.0/12) < 0.001: return "5π/12"
    if abs(b_frac - 1.0/2) < 0.001: return "π/2"
    if abs(b_frac - 7.0/12) < 0.001: return "7π/12"
    if abs(b_frac - 2.0/3) < 0.001: return "2π/3"
    if abs(b_frac - 3.0/4) < 0.001: return "3π/4"
    if abs(b_frac - 5.0/6) < 0.001: return "5π/6"
    if abs(b_frac - 1.0) < 0.001: return "π"
    return f"{b_frac:.4f}π"

# Scan all transitions × all complex times
all_hits = []

for (q1, q2), eigs in transitions.items():
    for a in reals:
        for b_frac in imag_fracs:
            b = float(b_frac) * math.pi
            t = complex(a, b)
            Z = Z_complex(eigs, t)
            mass = abs(Z) * m_e

            for qn, qm in pdg:
                dev = abs(mass - qm) / qm * 100
                if dev < 3.0:
                    all_hits.append((dev, qn, qm, q1, q2, a, b_frac, mass))

# Sort and print best per quark
all_hits.sort()

print(f"\n  BEST HITS (within 3% of PDG):\n")
print(f"  {'quark':>6s}  {'q₁→q₂':>6s}  {'Re(t)':>8s}  {'Im(t)':>8s}  "
      f"{'|Z|×m_e':>10s}  {'PDG':>10s}  {'dev':>6s}")
print("  " + "-" * 65)

seen = {}
for dev, qn, qm, q1, q2, a, b_frac, mass in all_hits:
    key = (qn, q1, q2)
    if key not in seen:
        seen[key] = True
        a_label = label_real(a)
        b_label = label_imag(b_frac)
        print(f"  {qn:>6s}  {q1}→{q2:2d}  {a_label:>8s}  {b_label:>8s}  "
              f"{mass:10.3f}  {qm:10.2f}  {dev:5.2f}%")

# Print the BEST single hit per quark (across all transitions)
print(f"\n\n  BEST SINGLE HIT PER QUARK:\n")
best_per = {}
for dev, qn, qm, q1, q2, a, b_frac, mass in all_hits:
    if qn not in best_per or dev < best_per[qn][0]:
        best_per[qn] = (dev, qm, q1, q2, a, b_frac, mass)

for qn in ['u', 'd', 's', 'c', 'b', 't']:
    if qn in best_per:
        dev, qm, q1, q2, a, b_frac, mass = best_per[qn]
        a_label = label_real(a)
        b_label = label_imag(b_frac)
        print(f"  {qn}: t = {a_label} + i·{b_label}  on q={q1}→{q2}  "
              f"|Z|×m_e = {mass:.3f} MeV  (PDG {qm}, {dev:.2f}%)")
    else:
        print(f"  {qn}: no hit within 3%")

print("\nDONE")
