# =============================================================================
# 14_curvature_period_gauge_test.sage
# Test: does ΔR + dim(G₂) = oscillation period at each Hecke transition?
#
# The improved down quark (0.20%) has:
#   transition q=3→5: ΔR = R(5) - R(3) = 12 - 0 = Z_A
#   oscillation period = 2π/(π/13) = 26 = 2*N₊
#   period - ΔR = 26 - 12 = 14 = dim(G₂)
#
# Test whether this holds at ALL transitions and ALL best quark times.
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
print(" TEST: ΔR + dim(G₂) = OSCILLATION PERIOD ?")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE WEYL-RICCI CURVATURE AT EACH HECKE FREQUENCY
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 WEYL-RICCI CURVATURE TABLE")
print("-" * 60)

M = BrandtModule(167)
N_forms = Newforms(167, 2, names='a')
golden_form = None
for f in N_forms:
    K_f = f.base_ring()
    if hasattr(K_f, 'degree') and K_f.degree() == 2:
        mp = K_f.defining_polynomial()
        coeffs = list(mp)
        if len(coeffs) == 3 and coeffs[0] == -1 and coeffs[1] == 1 and coeffs[2] == 1:
            golden_form = f
            break

R_vals = {}
for q in [2, 3, 5, 7, 11, 13]:
    weyl = q**2 - 3*q + 1
    aq = golden_form[q]
    ricci = int(aq.norm())
    R_vals[q] = weyl + ricci
    print("  q=%2d: Weyl=%3d + Ricci=%3d = R(q)=%4d" % (q, weyl, ricci, R_vals[q]))

# ═══════════════════════════════════════════════════════════════════════
# §2 CURVATURE JUMPS ACROSS TRANSITIONS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 CURVATURE JUMPS ΔR = R(q₂) - R(q₁)")
print("-" * 60)

transitions = [(2,3), (3,5), (5,7), (7,11), (11,13)]
delta_R = {}

for q1, q2 in transitions:
    dR = R_vals[q2] - R_vals[q1]
    delta_R[(q1,q2)] = dR
    print("  q=%d→%d: ΔR = R(%d) - R(%d) = %d - %d = %d" %
          (q1, q2, q2, q1, R_vals[q2], R_vals[q1], dR))

# ═══════════════════════════════════════════════════════════════════════
# §3 THE BEST QUARK TIMES FROM SCRIPT 46 (the actual scan results)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 BEST QUARK TIMES AND THEIR PERIODS")
print("-" * 60)

dim_G2 = 14

best_quarks = [
    ("u",  5, 7,  1.0/3,     3*math.pi/4,  "1/n_c",   "3π/4",   2.167, 2.16),
    ("d",  3, 5,  1.0/6,     math.pi/13,   "1/Z_B",   "π/N₊",   4.661, 4.67),
    ("d",  2, 3,  1.0/2,     math.pi/4,    "1/2",     "π/σ₁",   4.640, 4.67),
    ("s",  3, 5,  2*math.log((1+math.sqrt(5))/2), 0, "2ln(φ)", "0",   91.87, 93.4),
    ("c",  2, 3,  2.0,       0,            "q=2",     "0",      1241.2, 1275.0),
    ("u",  2, 3,  0,         math.pi/6,    "0",       "π/Z_B",  2.097, 2.16),
    ("u",  3, 5,  1.0/6,     3*math.pi/4,  "1/Z_B",   "3π/4",   2.175, 2.16),
]

print("\n  %-4s  %5s  %8s  %8s  %8s  %8s  %4s  %8s  %6s" % (
    "q", "q→q'", "Re(t)", "Im(t)", "period", "ΔR", "G₂", "per-ΔR", "match"))
print("  " + "-" * 72)

for name, q1, q2, re_t, im_t, re_str, im_str, mass, pdg in best_quarks:
    dR = delta_R[(q1,q2)]

    if im_t > 0.001:
        period = 2 * math.pi / im_t
    else:
        period = float('inf')

    if period < 1000:
        diff = period - dR
        match_g2 = "YES" if abs(diff - dim_G2) < 0.5 else ("%.1f" % diff)
        print("  %-4s  %d→%-2d  %8s  %8s  %8.3f  %8d  %4d  %8s  %6s" % (
            name, q1, q2, re_str, im_str, period, dR, dim_G2, match_g2,
            "%.2f%%" % (abs(mass-pdg)/pdg*100)))
    else:
        print("  %-4s  %d→%-2d  %8s  %8s      inf  %8d  %4d       —  %6s" % (
            name, q1, q2, re_str, im_str, dR, dim_G2,
            "%.2f%%" % (abs(mass-pdg)/pdg*100)))

# ═══════════════════════════════════════════════════════════════════════
# §4 SYSTEMATIC TEST: ΔR + dim(G₂) = period?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 SYSTEMATIC TEST: ΔR + 14 = period?")
print("-" * 60)

print("\n  If period = ΔR + dim(G₂), then Im(t) = 2π/(ΔR + 14)")
print("  Predicted oscillation frequencies:\n")

for q1, q2 in transitions:
    dR = delta_R[(q1,q2)]
    pred_period = dR + dim_G2
    pred_im = 2 * math.pi / pred_period if pred_period > 0 else 0
    pred_im_frac = pred_im / math.pi if pred_im > 0 else 0

    print("  q=%d→%d: ΔR=%3d, predicted period=%d, Im(t)=2π/%d=%.6f=%.6f×π" %
          (q1, q2, dR, pred_period, pred_period, pred_im, pred_im_frac))

    # Is the predicted period a framework integer?
    fw = {16: "σ₁²", 26: "2N₊", 36: "n_c·Z_A", 69: "n_c·m₇",
          24: "2Z_A", 12: "Z_A", 8: "rank", 14: "dim(G₂)",
          15: "H(167)", 28: "σ₁·b", 30: "h(E₈)", 48: "|Φ(F₄)|"}
    if pred_period in fw:
        print("    → period = %d = %s ✓" % (pred_period, fw[pred_period]))
    else:
        print("    → period = %d (check if framework)" % pred_period)

# ═══════════════════════════════════════════════════════════════════════
# §5 EVALUATE Z AT THE PREDICTED TIMES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 QUARK MASSES AT ΔR+14 PREDICTED TIMES")
print("-" * 60)

Bmod = BrandtModule(167)
I15 = matrix.identity(QQ, 15)

pdg_quarks = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275.0)]

# For each transition, compute DL eigenvalues
DL_eigs = {}
for q1, q2 in transitions:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    DL = ((q2+1)*I15 - Bq2) - ((q1+1)*I15 - Bq1)
    eigs = sorted([float(e) for e in DL.eigenvalues()], reverse=True)
    DL_eigs[(q1,q2)] = eigs

def Z_func(eigs, t):
    return sum(cmath.exp(-t * mu) for mu in eigs)

# For each transition, the predicted Im(t) = 2π/(ΔR+14)
# Try different Re(t) values from the framework grid
re_grid = [0, 1.0/12, 1.0/7, 1.0/6, 1.0/5, 1.0/4, 1.0/3,
           math.log((1+math.sqrt(5))/2), 0.5, 2.0/3, 1.0,
           2*math.log((1+math.sqrt(5))/2)]
re_labels = ["0", "1/12", "1/b", "1/Z_B", "1/S", "1/σ₁", "1/n_c",
             "ln(φ)", "1/2", "2/3", "1", "2ln(φ)"]

print("\n  Predicted Im(t) = 2π/(ΔR+14), scanning Re(t):\n")

for q1, q2 in transitions:
    dR = delta_R[(q1,q2)]
    pred_period = dR + dim_G2
    if pred_period <= 0:
        continue
    pred_im = 2 * math.pi / pred_period
    eigs = DL_eigs[(q1,q2)]

    print("  q=%d→%d (ΔR=%d, period=%d, Im=2π/%d):" % (q1, q2, dR, pred_period, pred_period))

    best_dev = 100
    best_entry = ""

    for re_val, re_label in zip(re_grid, re_labels):
        t = complex(re_val, pred_im)
        Z = Z_func(eigs, t)
        mass = abs(Z) * m_e

        for qn, qm in pdg_quarks:
            dev = abs(mass - qm) / qm * 100
            if dev < 10:
                entry = "    Re=%6s: |Z|×m_e=%8.3f MeV ≈ %s (%.2f%%)" % (
                    re_label, mass, qn, dev)
                print(entry)
                if dev < best_dev:
                    best_dev = dev
                    best_entry = entry

    if best_dev > 10:
        print("    no hit < 10%")
    print()

print("=" * 72)
print(" DONE")
print("=" * 72)
