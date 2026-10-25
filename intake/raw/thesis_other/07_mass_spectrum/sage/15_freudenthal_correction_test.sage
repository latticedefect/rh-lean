# =============================================================================
# 15_freudenthal_correction_test.sage
# Test: does the gauge correction to period = ΔR + correction climb the
# Freudenthal ladder at deeper Hecke transitions?
#
# Light quarks: correction = dim(G₂) = 14
# Charm:        correction = dim(F₄) = 52 ?
# Bottom:       correction = dim(E₇_fund) = 56 or dim(E₆) = 78 ?
# Top:          correction = dim(E₇) = 133 or dim(E₈) = 248 ?
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
import math
import cmath

RF = RealField(200)
PI = RF(pi)
PHI = RF((1 + RF(5).sqrt()) / 2)
m_e = 0.51099895

print("=" * 72)
print(" FREUDENTHAL CORRECTION TEST")
print("=" * 72)

# Curvature jumps (from script 14)
delta_R = {(2,3): 2, (3,5): 12, (5,7): 22, (7,11): 55, (11,13): 47}

# The Freudenthal ladder
freudenthal = [
    ("dim(G₂)", 14),
    ("dim(J₃(O))", 27),
    ("dim(F₄)", 52),
    ("dim(E₇_fund)", 56),
    ("dim(E₆)", 78),
    ("dim(E₇)", 133),
    ("dim(E₈) - rank", 240),
    ("dim(E₈)", 248),
]

# Build partition functions
Bmod = BrandtModule(167)
I15 = matrix.identity(QQ, 15)

DL_eigs = {}
for q1, q2 in delta_R:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1)
    DL_eigs[(q1,q2)] = sorted([float(e) for e in DL.eigenvalues()], reverse=True)

def Z_func(eigs, t):
    return sum(cmath.exp(-t * mu) for mu in eigs)

pdg = {'u': 2.16, 'd': 4.67, 's': 93.4, 'c': 1275.0, 'b': 4180.0, 't': 172570.0}

# Re(t) grid
re_grid = [
    (0, "0"), (1.0/12, "1/12"), (1.0/7, "1/b"), (1.0/6, "1/Z_B"),
    (1.0/5, "1/S"), (1.0/4, "1/σ₁"), (1.0/3, "1/n_c"),
    (math.log((1+math.sqrt(5))/2), "ln(φ)"), (0.5, "1/2"),
    (2.0/3, "2/3"), (1.0, "1"),
    (2*math.log((1+math.sqrt(5))/2), "2ln(φ)"),
    (2.0, "2"), (3.0, "3"), (4.0, "4"), (5.0, "5"),
]

# ═══════════════════════════════════════════════════════════════════════
# §1 TEST EVERY CORRECTION × EVERY TRANSITION × EVERY Re(t)
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 SCAN: correction from Freudenthal ladder at each transition")
print("-" * 72)

for q1, q2 in [(2,3), (3,5), (5,7), (7,11), (11,13)]:
    dR = delta_R[(q1,q2)]
    eigs = DL_eigs[(q1,q2)]

    print("\n  q=%d→%d (ΔR=%d):" % (q1, q2, dR))

    for corr_name, corr_val in freudenthal:
        period = dR + corr_val
        if period <= 0:
            continue
        im_t = 2 * math.pi / period

        best_dev = 100
        best_quark = ""
        best_re = ""
        best_mass = 0

        for re_val, re_label in re_grid:
            t = complex(re_val, im_t)
            Z = Z_func(eigs, t)
            mass = abs(Z) * m_e

            for qn, qm in pdg.items():
                dev = abs(mass - qm) / qm * 100
                if dev < best_dev:
                    best_dev = dev
                    best_quark = qn
                    best_re = re_label
                    best_mass = mass

        if best_dev < 5:
            print("    +%-16s period=%4d  Re=%-8s  %s=%.1f MeV (%.2f%%) <<<" %
                  (corr_name, period, best_re, best_quark, best_mass, best_dev))
        elif best_dev < 15:
            print("    +%-16s period=%4d  Re=%-8s  %s=%.1f MeV (%.1f%%)" %
                  (corr_name, period, best_re, best_quark, best_mass, best_dev))

# ═══════════════════════════════════════════════════════════════════════
# §2 THE BEST ASSIGNMENT: which correction at which transition?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n" + "=" * 72)
print(" §2 BEST CORRECTION ASSIGNMENT PER QUARK")
print("=" * 72)

# Collect ALL hits < 5%
all_hits = []

for q1, q2 in [(2,3), (3,5), (5,7), (7,11), (11,13)]:
    dR = delta_R[(q1,q2)]
    eigs = DL_eigs[(q1,q2)]

    for corr_name, corr_val in freudenthal:
        period = dR + corr_val
        if period <= 0:
            continue
        im_t = 2 * math.pi / period

        for re_val, re_label in re_grid:
            t = complex(re_val, im_t)
            Z = Z_func(eigs, t)
            mass = abs(Z) * m_e

            for qn, qm in pdg.items():
                dev = abs(mass - qm) / qm * 100
                if dev < 5:
                    all_hits.append((dev, qn, qm, q1, q2, corr_name, corr_val,
                                   period, re_label, mass))

all_hits.sort()

print("\n  BEST HIT PER QUARK:\n")
seen = set()
for dev, qn, qm, q1, q2, cn, cv, period, re_label, mass in all_hits:
    if qn not in seen:
        seen.add(qn)
        print("  %s: q=%d→%d  corr=+%-16s period=%3d  Re=%-8s  "
              "mass=%.1f MeV (PDG %.1f, %.2f%%)" %
              (qn, q1, q2, cn, period, re_label, mass, qm, dev))

# Check which quarks are still missing
for qn in ['u', 'd', 's', 'c', 'b', 't']:
    if qn not in seen:
        print("  %s: no hit within 5%%" % qn)

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
