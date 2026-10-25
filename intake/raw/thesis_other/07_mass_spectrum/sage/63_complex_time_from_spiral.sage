"""
Derive complex-time values from the golden spiral geometry.
2026-06-25

The golden spiral: r(theta) = r0 * phi^(theta/360)
with r0 = 1/sqrt(167) (AL fixed point).

Miller planes at 0, 120, 240 degrees (projected along [111]).
Each crossing IS a complex time t = r * e^(i*theta).

Question: do the scanned quark times correspond to specific
spiral crossings?
"""

import math
import cmath
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
r0 = 1 / math.sqrt(167)
m_e = 0.51099895

Bmod = BrandtModule(167)
B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)
I15 = matrix.identity(QQ, 15)

# The scanned quark times from the handoff
quark_times = {
    'u': complex(1/3, 3*math.pi/4),
    'd': complex(1/6, math.pi/13),
    's': complex(2*math.log(phi_f), 0),
    'c': complex(2, 0),
    'b': complex(-1, 2*math.pi/3),
    't': complex(-3*math.log(phi_f), 3*math.pi/4),
}
pdg = {'u': 2.16, 'd': 4.67, 's': 93.4, 'c': 1275, 'b': 4180, 't': 172570}

# The spiral: t_spiral(theta) = r(theta) * e^(i*theta)
# where r(theta) = r0 * phi^(theta/360)
# and theta is in degrees

# Miller crossings at theta = 120*k degrees (k = 0,1,2,3,...)
# At crossing k on plane p (p=0,1,2 for R,G,B):
#   theta = 120*k + 120*p/3... no, planes are at 0, 120, 240
#   crossing number n: theta_n = 120 * n (every plane crossing)

print("=" * 80)
print("§1. SPIRAL CROSSINGS → COMPLEX TIMES")
print("=" * 80)

print(f"\n  r0 = 1/sqrt(167) = {r0:.6f}")
print(f"  phi = {phi_f:.6f}")
print(f"  Growth per 120° = phi^(1/3) = {phi_f**(1.0/3):.6f}")
print(f"  Growth per 360° = phi = {phi_f:.6f}")

# For each crossing n (every 120°):
#   theta_n = n * 120° = n * 2*pi/3 radians
#   r_n = r0 * phi^(n/3)
#   t_n = r_n * e^(i * theta_n) = r0 * phi^(n/3) * e^(i*n*2*pi/3)

print(f"\n  Spiral crossing times t_n = r0 * phi^(n/3) * e^(i*n*2pi/3):")
print(f"  {'n':>3s}  {'r':>10s}  {'Re(t)':>12s}  {'Im(t)':>12s}  {'|t|':>10s}")
print("  " + "-" * 55)

for n in range(-10, 35):
    r_n = r0 * phi_f**(n/3.0)
    theta_n = n * 2*math.pi/3
    t_n = r_n * cmath.exp(1j * theta_n)

    print(f"  {n:3d}  {r_n:10.6f}  {t_n.real:12.6f}  {t_n.imag:12.6f}  {abs(t_n):10.6f}")

# Now: which crossings match the scanned quark times?
print(f"\n" + "=" * 80)
print("§2. MATCHING SCANNED TIMES TO CROSSINGS")
print("=" * 80)

for qname, t_scan in quark_times.items():
    # Find the crossing n that best matches
    best_n = None
    best_err = 999

    for n in range(-20, 50):
        r_n = r0 * phi_f**(n/3.0)
        theta_n = n * 2*math.pi/3
        t_n = r_n * cmath.exp(1j * theta_n)

        err = abs(t_n - t_scan)
        if err < best_err:
            best_err = err
            best_n = n

    r_best = r0 * phi_f**(best_n/3.0)
    theta_best = best_n * 2*math.pi/3
    t_best = r_best * cmath.exp(1j * theta_best)

    print(f"\n  {qname}: scanned t = {t_scan.real:.4f} + {t_scan.imag:.4f}i")
    print(f"    best crossing n={best_n}: t = {t_best.real:.4f} + {t_best.imag:.4f}i")
    print(f"    error |t_scan - t_spiral| = {best_err:.4f}")
    print(f"    relative = {best_err/abs(t_scan):.2%}" if abs(t_scan) > 0.01 else "")

# The scanned times DON'T sit on the simple spiral crossings
# because the spiral crossings have t = r * e^(i*n*2pi/3)
# which has specific phase relationships. The scanned times
# have phases like pi/6, pi/4, 2pi/3, 3pi/4 which are NOT
# multiples of 2pi/3.

# HOWEVER: the PARTITION FUNCTION on the spiral gives masses
# at specific crossings (from script 51). Let's check what
# crossing numbers give masses, and whether those crossing
# numbers are framework integers.

print(f"\n" + "=" * 80)
print("§3. PARTITION FUNCTION ON SPIRAL CROSSINGS")
print("=" * 80)

# Compute Z on transitions at each spiral crossing
for transition, label in [((2,3), 'q=2→3'), ((3,5), 'q=3→5'), ((5,7), 'q=5→7')]:
    q1, q2 = transition
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = matrix(RDF, ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1))
    eigs = sorted([float(e) for e in DL.eigenvalues()], reverse=True)

    print(f"\n  Transition {label}:")
    print(f"  {'n':>3s}  {'r':>8s}  {'|Z|*m_e':>12s}  {'nearest quark':>15s}  {'dev':>8s}")
    print("  " + "-" * 55)

    for n in range(-5, 35):
        r_n = r0 * phi_f**(n/3.0)
        theta_n = n * 2*math.pi/3
        t_n = complex(r_n * math.cos(theta_n), r_n * math.sin(theta_n))

        Z = sum(cmath.exp(-t_n * mu) for mu in eigs)
        mass = abs(Z) * m_e

        # Find nearest quark
        nearest = min(pdg.items(), key=lambda x: abs(x[1] - mass))
        dev = abs(mass - nearest[1]) / nearest[1]

        if 1.0 < mass < 200000 and dev < 0.10:
            print(f"  {n:3d}  {r_n:8.4f}  {mass:12.2f}  {nearest[0]:>15s}  {dev:7.2%}")

print(f"\n" + "=" * 80)
print("§4. THE ANGULAR STRUCTURE — WHY THE PHASES DIFFER")
print("=" * 80)

# The scanned times have specific phases:
# u: 3pi/4 = 135° — between [101] and [011] planes
# d: pi/13 = 13.8° — near the [110] plane
# s: 0 — ON the real axis
# c: 0 — ON the real axis
# b: 2pi/3 = 120° — AT the [101] plane
# t: 3pi/4 = 135° — between [101] and [011] planes

phases_deg = {
    'u': float(3*180/4),      # 135°
    'd': float(180/13),        # 13.8°
    's': 0.0,                  # 0°
    'c': 0.0,                  # 0°
    'b': float(2*180/3),       # 120°
    't': float(3*180/4),       # 135°
}

print(f"\n  Quark phases (degrees):")
for q, phase in phases_deg.items():
    plane = "ON [110]" if abs(phase % 120) < 5 else \
            "ON [101]" if abs((phase-120) % 360) < 5 else \
            "ON [011]" if abs((phase-240) % 360) < 5 else \
            "ON real axis" if abs(phase) < 1 else \
            "between planes ({:.1f} deg)".format(phase)
    print("    {}: {:6.1f} deg -- {}".format(q, phase, plane))

# The bottom at 120° sits ON a Miller plane
# The up and top at 135° are at 120° + 15° = Miller + pi/12
# The down at 13.8° is near but not on [110]

print(f"\n  Key angle: 15° = pi/12 = half of 30° = half of hexagonal")
print(f"  135° = 120° + 15° = Miller plane + half hexagonal offset")
print(f"  The up and top quarks are BETWEEN Miller planes,")
print(f"  offset by the half-hexagonal angle pi/12.")

# The bottom IS on a Miller plane (120° exactly)
# Does this connect to the Freudenthal tower?
# bottom: 2pi/3 = 120° = the Miller angle
# the Freudenthal dressing uses 56/17 and 248/6
# 56 = dim E7_fund, 17 = H(197)
# The Miller angle IS the fundamental period of the 3-colouring

print(f"\n  Bottom: phase = 2pi/3 = 120° = THE Miller plane angle")
print(f"  This IS the Z_3 period — the bottom quark sits")
print(f"  AT the Miller plane crossing, not between them.")
print(f"  The Freudenthal tower dressing (56/17) operates")
print(f"  AT the colour period, not off it.")

print(f"\n  The angular structure:")
print(f"    Real axis (0°): s, c — the Atkin-Lehner collapsed quarks")
print(f"    Miller plane (120°): b — the E7 Freudenthal quark")
print(f"    Inter-plane (135°): u, t — the lightest and heaviest")
print(f"    Near-[110] (13.8°): d — at the critical line")

print("\nDONE")
