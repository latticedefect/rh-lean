# =============================================================================
# 40_orbit_b_split_complex_time.sage
# Test: does the orbit-b 12 = 4+8 split follow from complex-time closure?
#
# The quark Wick closure gives periods {Z_A=12, rank=8} at angles {π/Z_B, π/σ₁}.
# The cascade folds give 1+2+4+8 = 15.
# Hypothesis: the 12 orbit-b eigenvalues split into
#   4 = σ₁ modes that close at the σ₁ period (square/Bekenstein)
#   8 = rank modes that close at the rank period (E₈)
#
# Tests:
# 1. Compute the complex-time partition function Z(t) for each orbit-b eigenvalue
# 2. Check which eigenvalues close at t = iπ/σ₁ vs t = iπ/Z_B
# 3. Check whether the Hecke operator T₃ splits the 12 into 4+8
# 4. Check the simultaneous (T₂, T₃) eigenvalue pairs for grouping
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
import math

RF = RealField(60)
PHI = RF((1 + RF(5).sqrt()) / 2)

print("=" * 72)
print(" ORBIT-B SPLIT 4+8: COMPLEX-TIME CLOSURE TEST")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE 15 EIGENVALUES AND THE ORBIT-B SUBSET
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 EIGENVALUES")
print("-" * 60)

B2 = BrandtModule(167).hecke_matrix(2)
B3 = BrandtModule(167).hecke_matrix(3)

# Simultaneous diagonalization
phi_val = float(PHI)
inv_phi = float(1/PHI)

# Get eigenvectors of B2
edata = B2.eigenvectors_right()

eigpairs = []  # (lambda2, lambda3, sector)
for eval2, vecs, mult in edata:
    for v in vecs:
        B3v = B3 * v
        for j in range(len(v)):
            if abs(v[j]) > 1e-10:
                eval3 = float(B3v[j] / v[j])
                break
        e2 = float(eval2)
        if abs(e2 - 3.0) < 0.01:
            sector = "Eisenstein"
        elif abs(e2 - inv_phi) < 0.05 or abs(e2 + phi_val) < 0.05:
            sector = "orbit-a"
        else:
            sector = "orbit-b"
        eigpairs.append((e2, eval3, sector))

eigpairs.sort(key=lambda x: x[0], reverse=True)

orbitb = [(e2, e3) for e2, e3, s in eigpairs if s == "orbit-b"]
print("  %d orbit-b eigenvalue pairs (T₂, T₃):" % len(orbitb))
for i, (e2, e3) in enumerate(orbitb):
    print("    %2d: T₂=%+8.4f  T₃=%+8.4f" % (i, e2, e3))

# ═══════════════════════════════════════════════════════════════════════
# §2 COMPLEX-TIME PARTITION FUNCTION AT EACH ORBIT-B EIGENVALUE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 COMPLEX-TIME PARTITION FUNCTION")
print("-" * 60)

# Z(t) = 1/(1 - e^(-t*lambda)) for each mode
# At complex time t = a + bi:
# e^(-t*lambda) = e^(-a*lambda) * e^(-i*b*lambda)
# The mode CLOSES when the phase b*lambda = 2πk for integer k
# i.e. when lambda = 2πk/b

# Test times from the quark sector:
test_times = [
    ("iπ/Z_B = iπ/6", 0, math.pi/6),
    ("iπ/σ₁ = iπ/4", 0, math.pi/4),
    ("1/2 + iπ/σ₁", 0.5, math.pi/4),
    ("1/2 + iπ/N₊", 0.5, math.pi/13),
    ("iπ/n_c = iπ/3", 0, math.pi/3),
    ("iπ/b = iπ/7", 0, math.pi/7),
]

print("  For each orbit-b eigenvalue, compute |Z(t)| at framework complex times:")
print()

for label, a, b in test_times:
    print("  t = %s:" % label)
    vals = []
    for i, (e2, e3) in enumerate(orbitb):
        # Z = 1/(1 - exp(-t*lambda))
        t = complex(a, b)
        arg = -t * e2
        exp_val = math.e ** arg.real * complex(math.cos(arg.imag), math.sin(arg.imag))
        denom = 1 - exp_val
        if abs(denom) > 1e-15:
            Z = 1.0 / abs(denom)
        else:
            Z = float('inf')
        vals.append((i, e2, Z))

    # Sort by |Z| to see grouping
    vals.sort(key=lambda x: x[2], reverse=True)
    for i, e2, Z in vals:
        print("      λ₂=%+8.4f  |Z|=%10.4f" % (e2, Z))
    print()

# ═══════════════════════════════════════════════════════════════════════
# §3 CLOSURE TEST: WHICH EIGENVALUES HAVE NEAR-INTEGER PHASE?
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 CLOSURE TEST: phase = b*lambda / (2π) near integer?")
print("-" * 60)

for label, a, b in [("π/σ₁", 0, math.pi/4), ("π/Z_B", 0, math.pi/6)]:
    print("\n  At Im(t) = %s:" % label)
    print("  %-4s  %-10s  %-14s  %-10s  %-8s" %
          ("#", "lambda₂", "phase/(2π)", "frac part", "closes?"))
    print("  " + "-" * 50)

    close_count = 0
    for i, (e2, e3) in enumerate(orbitb):
        phase = b * e2 / (2 * math.pi)
        frac = phase - round(phase)
        closes = abs(frac) < 0.1
        if closes:
            close_count += 1
        print("  %-4d  %+10.4f  %14.6f  %10.6f  %s" %
              (i, e2, phase, frac, "YES" if closes else "no"))

    print("  → %d eigenvalues close at this period" % close_count)

# ═══════════════════════════════════════════════════════════════════════
# §4 THE T₃ EIGENVALUE SPLIT
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 T₃ EIGENVALUE SPLIT OF ORBIT-B")
print("-" * 60)

# Sort orbit-b by T₃ eigenvalue
orbitb_by_t3 = sorted(orbitb, key=lambda x: x[1], reverse=True)

print("  Orbit-b sorted by T₃ eigenvalue:")
for i, (e2, e3) in enumerate(orbitb_by_t3):
    print("    %2d: T₂=%+8.4f  T₃=%+8.4f" % (i, e2, e3))

# Find gaps in T₃
t3_vals = [p[1] for p in orbitb_by_t3]
gaps = [(t3_vals[i] - t3_vals[i+1], i) for i in range(len(t3_vals)-1)]
gaps.sort(reverse=True)

print("\n  Largest gaps in T₃:")
for gap, pos in gaps[:3]:
    print("    gap=%.4f between positions %d and %d" % (gap, pos, pos+1))

# Check: does the largest gap split 4+8?
best_pos = gaps[0][1]
g1 = orbitb_by_t3[:best_pos+1]
g2 = orbitb_by_t3[best_pos+1:]
print("\n  Split at largest T₃ gap: %d + %d" % (len(g1), len(g2)))

if len(g1) == 4 and len(g2) == 8:
    print("  → 4+8 SPLIT ✓")
elif len(g1) == 8 and len(g2) == 4:
    print("  → 8+4 SPLIT ✓")
else:
    print("  → NOT 4+8")

# ═══════════════════════════════════════════════════════════════════════
# §5 THE SIGN OF T₂ × SIGN OF T₃ CROSS-TABLE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 SIGN CROSS-TABLE (T₂ sign × T₃ sign) ON ORBIT-B")
print("-" * 60)

pp = [(e2, e3) for e2, e3 in orbitb if e2 > 0 and e3 > 0]
pn = [(e2, e3) for e2, e3 in orbitb if e2 > 0 and e3 < 0]
np_ = [(e2, e3) for e2, e3 in orbitb if e2 < 0 and e3 > 0]
nn = [(e2, e3) for e2, e3 in orbitb if e2 < 0 and e3 < 0]

print("  T₂>0, T₃>0: %d eigenvalues" % len(pp))
print("  T₂>0, T₃<0: %d eigenvalues" % len(pn))
print("  T₂<0, T₃>0: %d eigenvalues" % len(np_))
print("  T₂<0, T₃<0: %d eigenvalues" % len(nn))
print()
print("  T₂>0 total: %d" % (len(pp) + len(pn)))
print("  T₂<0 total: %d" % (len(np_) + len(nn)))
print("  T₃>0 total: %d" % (len(pp) + len(np_)))
print("  T₃<0 total: %d" % (len(pn) + len(nn)))

# ═══════════════════════════════════════════════════════════════════════
# §6 THE T₅ EIGENVALUE — DOES RAMIFICATION SPLIT THE 12?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 T₅ (WEAK/RAMIFIED) ON ORBIT-B")
print("-" * 60)

B5 = BrandtModule(167).hecke_matrix(5)

# Get T₅ eigenvalues for each orbit-b eigenvector
orbitb_t5 = []
for eval2, vecs, mult in edata:
    for v in vecs:
        e2 = float(eval2)
        if abs(e2 - 3.0) < 0.01 or abs(e2 - inv_phi) < 0.05 or abs(e2 + phi_val) < 0.05:
            continue
        B3v = B3 * v
        B5v = B5 * v
        for j in range(len(v)):
            if abs(v[j]) > 1e-10:
                e3 = float(B3v[j] / v[j])
                e5 = float(B5v[j] / v[j])
                break
        orbitb_t5.append((e2, e3, e5))

orbitb_t5.sort(key=lambda x: x[0], reverse=True)

print("  Orbit-b simultaneous eigenvalues (T₂, T₃, T₅):")
for i, (e2, e3, e5) in enumerate(orbitb_t5):
    print("    %2d: T₂=%+8.4f  T₃=%+8.4f  T₅=%+8.4f" % (i, e2, e3, e5))

# Check T₅ sign split
t5_pos = sum(1 for _, _, e5 in orbitb_t5 if e5 > 0)
t5_neg = sum(1 for _, _, e5 in orbitb_t5 if e5 < 0)
print("\n  T₅ > 0: %d" % t5_pos)
print("  T₅ < 0: %d" % t5_neg)
if t5_pos == 4 and t5_neg == 8:
    print("  → T₅ sign splits orbit-b 4+8! ✓")
elif t5_pos == 8 and t5_neg == 4:
    print("  → T₅ sign splits orbit-b 8+4! ✓")
else:
    print("  → T₅ sign split: %d+%d (not 4+8)" % (t5_pos, t5_neg))

# ═══════════════════════════════════════════════════════════════════════
# §7 THE T₇ EIGENVALUE — DOES GRAVITY SPLIT THE 12?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§7 T₇ (GRAVITY) ON ORBIT-B")
print("-" * 60)

B7 = BrandtModule(167).hecke_matrix(7)

orbitb_t7 = []
for eval2, vecs, mult in edata:
    for v in vecs:
        e2 = float(eval2)
        if abs(e2 - 3.0) < 0.01 or abs(e2 - inv_phi) < 0.05 or abs(e2 + phi_val) < 0.05:
            continue
        B7v = B7 * v
        for j in range(len(v)):
            if abs(v[j]) > 1e-10:
                e7 = float(B7v[j] / v[j])
                break
        orbitb_t7.append((e2, e7))

orbitb_t7.sort(key=lambda x: x[0], reverse=True)

print("  Orbit-b (T₂, T₇) pairs:")
for i, (e2, e7) in enumerate(orbitb_t7):
    print("    %2d: T₂=%+8.4f  T₇=%+8.4f" % (i, e2, e7))

t7_pos = sum(1 for _, e7 in orbitb_t7 if e7 > 0)
t7_neg = sum(1 for _, e7 in orbitb_t7 if e7 < 0)
print("\n  T₇ > 0: %d" % t7_pos)
print("  T₇ < 0: %d" % t7_neg)
if t7_pos == 4 and t7_neg == 8:
    print("  → T₇ sign splits orbit-b 4+8! ✓")
elif t7_pos == 8 and t7_neg == 4:
    print("  → T₇ sign splits orbit-b 8+4! ✓")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
