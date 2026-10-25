"""
The quark partition function at COMPLEX time.
2026-06-25

Time is cyclical (jitterbug, ABC stacking, Phase 2 breathing)
and complex (Wick rotation, Hashimoto eigenvalues on the Ramanujan
circle, Ihara substitution u = q^{-s} with Re(s) = 1/2).

The partition function Z(t) = Tr(e^{-t ΔL}) evaluated at complex t
on the Ramanujan circle |u| = 1/√q should give quark masses.
The Lee-Yang zeros sit on |z| = 1 — the UNIT circle in complex time.
"""

import math
import cmath
from sage.all import *

m_e = 0.51099895
phi_f = (1 + math.sqrt(5)) / 2
Bmod = BrandtModule(167)

B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)
I15 = matrix.identity(QQ, 15)
Delta = B3 - B2
DeltaL = I15 - Delta  # L₃ - L₂

DL_eigs = sorted([float(e) for e in DeltaL.eigenvalues()], reverse=True)

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0), ('b', 4180.0), ('t', 172570.0)]

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("§1. Z_quark AT COMPLEX TIME t = a + bi")
print("=" * 80)

def Z_complex(eigs, t_complex):
    """Partition function at complex time."""
    return sum(cmath.exp(-t_complex * mu) for mu in eigs)

# The Ramanujan circle: |u| = 1/√q at q=2, so |u| = 1/√2
# Under the Ihara substitution u = q^{-s}, this gives Re(s) = 1/2
# The "time" on the Ramanujan circle: t = -ln(u)/something
# On the unit circle: t = iθ for θ ∈ [0, 2π)

print(f"\n  Z_quark on the unit circle t = iθ:")
print(f"  {'θ/π':>8s}  {'|Z|':>10s}  {'Re(Z)':>10s}  {'Im(Z)':>10s}  {'|Z|×m_e':>10s}")
print("  " + "-" * 55)

for theta_frac in [0, 1/12, 1/6, 1/4, 1/3, 5/12, 1/2, 7/12, 2/3, 3/4, 5/6, 11/12, 1]:
    theta = float(theta_frac) * math.pi
    t = complex(0, theta)
    Z = Z_complex(DL_eigs, t)
    mass = abs(Z) * m_e

    match = ""
    for qn, qm in pdg:
        dev = abs(mass - qm) / qm * 100
        if dev < 10:
            match = f" ≈ {qn} ({dev:.1f}%)"

    print(f"  {float(theta_frac):8.4f}  {abs(Z):10.4f}  {Z.real:10.4f}  {Z.imag:10.4f}"
          f"  {mass:10.3f}{match}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§2. Z_quark AT t = ln(φ)·(a + bi) — the golden complex time")
print("=" * 80)

ln_phi = math.log(phi_f)

print(f"\n  Z at t = ln(φ)·(1 + iθ/π) — real part fixed at ln(φ):")
print(f"  {'θ/π':>8s}  {'|Z|':>10s}  {'|Z|×m_e':>10s}")
print("  " + "-" * 35)

for theta_frac in [0, 1/12, 1/6, 1/4, 1/3, 1/2, 2/3, 1, 3/2, 2, 3]:
    t = complex(ln_phi, float(theta_frac) * math.pi)
    Z = Z_complex(DL_eigs, t)
    mass = abs(Z) * m_e

    match = ""
    for qn, qm in pdg:
        dev = abs(mass - qm) / qm * 100
        if dev < 10:
            match = f" ≈ {qn} ({dev:.1f}%)"

    print(f"  {float(theta_frac):8.4f}  {abs(Z):10.4f}  {mass:10.3f}{match}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§3. Z_quark AT THE HASHIMOTO EIGENVALUE")
print("=" * 80)

# The Hashimoto non-backtracking eigenvalues of the orbit-a at q=2:
# μ± = (-1 ± i√7)/2, with |μ| = √2
# These live on the Ramanujan circle |μ| = √q = √2

mu_hash = complex(-0.5, math.sqrt(7)/2)  # (-1+i√7)/2
print(f"\n  Hashimoto eigenvalue: μ = (-1+i√7)/2 = {mu_hash}")
print(f"  |μ| = {abs(mu_hash):.6f} = √2 = {math.sqrt(2):.6f}")

# Evaluate Z at t = μ_hash (the Hashimoto time)
Z_hash = Z_complex(DL_eigs, mu_hash)
mass_hash = abs(Z_hash) * m_e
print(f"  Z(μ) = {Z_hash}")
print(f"  |Z(μ)| = {abs(Z_hash):.4f}")
print(f"  |Z(μ)|×m_e = {mass_hash:.3f} MeV")

for qn, qm in pdg:
    dev = abs(mass_hash - qm) / qm * 100
    if dev < 15:
        print(f"    ≈ {qn} ({dev:.1f}%)")

# Also at μ_conjugate
mu_hash_conj = complex(-0.5, -math.sqrt(7)/2)
Z_hash_conj = Z_complex(DL_eigs, mu_hash_conj)
print(f"\n  Z(μ̄) = {Z_hash_conj}")
print(f"  |Z(μ̄)|×m_e = {abs(Z_hash_conj) * m_e:.3f} MeV")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§4. Z AT t = 2πi/n FOR n = framework integers")
print("=" * 80)

# Cyclical time: period 2π, the ABC stacking cycle
# The quark should live at t = 2πi/n where n is a framework integer

print(f"\n  Z at t = 2πi/n:")
for n in [3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15]:
    t = complex(0, 2*math.pi/n)
    Z = Z_complex(DL_eigs, t)
    mass = abs(Z) * m_e
    match = ""
    for qn, qm in pdg:
        dev = abs(mass - qm) / qm * 100
        if dev < 10:
            match = f" ≈ {qn} ({dev:.1f}%)"
    print(f"    n={n:3d}: |Z(2πi/{n})|×m_e = {mass:10.3f} MeV{match}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§5. Z AT MIXED COMPLEX TIME t = a + 2πi/n")
print("=" * 80)

# The physical time has both a real part (the flow/decay) and
# an imaginary part (the oscillation/cycle)
# Try t = ln(φ^k) + 2πi/n for various k and n

print(f"\n  Z at t = k·ln(φ) + 2πi/n:")
for k in [1, 2, 3]:
    for n in [3, 4, 6, 7, 12, 13, 15]:
        t = complex(k * ln_phi, 2*math.pi/n)
        Z = Z_complex(DL_eigs, t)
        mass = abs(Z) * m_e
        match = ""
        for qn, qm in pdg:
            dev = abs(mass - qm) / qm * 100
            if dev < 10:
                match = f" ≈ {qn} ({dev:.1f}%)"
        if match:
            print(f"    k={k}, n={n:3d}: t = {k}·ln(φ) + 2πi/{n}  "
                  f"|Z|×m_e = {mass:10.3f} MeV{match}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§6. SCAN: ALL t = a + bi WITH a,b ON FRAMEWORK GRID")
print("=" * 80)

# Systematic scan over framework-valued complex times
framework_reals = [0, 1.0/12, 1.0/6, 1.0/4, 1.0/3, ln_phi, 1.0/2,
                   2.0/3, 1.0, ln_phi*2, 2.0, ln_phi*3, 3.0]
framework_imags = [0, math.pi/15, math.pi/12, math.pi/7, math.pi/6,
                   math.pi/5, math.pi/4, math.pi/3, math.pi/2,
                   2*math.pi/3, math.pi]

hits = []
for a in framework_reals:
    for b in framework_imags:
        t = complex(a, b)
        Z = Z_complex(DL_eigs, t)
        mass = abs(Z) * m_e
        for qn, qm in pdg:
            dev = abs(mass - qm) / qm * 100
            if dev < 5:
                hits.append((dev, qn, qm, a, b, mass))

hits.sort()
print(f"\n  Best hits (within 5% of PDG):")
seen = set()
for dev, qn, qm, a, b, mass in hits:
    if qn not in seen:
        seen.add(qn)
        a_str = f"{a:.4f}"
        b_str = f"{b:.4f}"
        # Try to identify a and b
        if abs(a - ln_phi) < 0.001: a_str = "ln(φ)"
        if abs(a - 2*ln_phi) < 0.001: a_str = "2ln(φ)"
        if abs(a - 3*ln_phi) < 0.001: a_str = "3ln(φ)"
        if abs(a - 1.0/3) < 0.001: a_str = "1/3"
        if abs(a - 1.0/4) < 0.001: a_str = "1/4"
        if abs(a - 1.0/6) < 0.001: a_str = "1/6"
        if abs(a - 1.0/12) < 0.001: a_str = "1/12"
        if abs(b - math.pi/3) < 0.001: b_str = "π/3"
        if abs(b - math.pi/4) < 0.001: b_str = "π/4"
        if abs(b - math.pi/6) < 0.001: b_str = "π/6"
        if abs(b - math.pi/7) < 0.001: b_str = "π/7"
        if abs(b - math.pi/5) < 0.001: b_str = "π/5"
        if abs(b - math.pi/12) < 0.001: b_str = "π/12"
        if abs(b - math.pi/15) < 0.001: b_str = "π/15"
        if abs(b - math.pi/2) < 0.001: b_str = "π/2"
        if abs(b - 2*math.pi/3) < 0.001: b_str = "2π/3"
        if abs(b - math.pi) < 0.001: b_str = "π"
        if abs(b) < 0.001: b_str = "0"

        print(f"    {qn}: t = {a_str} + i·{b_str},  |Z|×m_e = {mass:.3f} MeV "
              f"(PDG {qm}, {dev:.2f}%)")

print("\nDONE")
