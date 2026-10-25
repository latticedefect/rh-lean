# =============================================================================
# 13_quark_masses_hecke_transitions.sage
# Quark masses from the partition function at the CORRECT Hecke transition
# for each quark's compression depth (§7.7.1d compression ladder).
#
# Each quark lives at a specific q -> q' Hecke transition:
#   up, down:  q=2 -> q=3  (zero in-plane, purely inter-plane)
#   strange:   q=3 -> q=5  (golden field collapses at q=5)
#   charm:     q=5 -> q=7  (coordination saturates)
#   bottom:    q=7 -> q=11 (E7 fundamental opens)
#   top:       q=11 -> q=13 (full E8 adjoint)
#
# Complex times from the Wick closure mechanism:
#   Tiling quarks: Im(t) = pi/(CM lattice integer), period = framework int
#   Non-tiling: Re(t) only (phi can't tile -> pure decay)
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

CF = ComplexField(200)
RF = RealField(200)
PI = RF(pi)
PHI = RF((1 + RF(5).sqrt()) / 2)
m_e = RF(0.51099895)  # MeV

print("=" * 72)
print(" QUARK MASSES FROM HECKE TRANSITION PARTITION FUNCTIONS")
print("=" * 72)

p = 167
M = BrandtModule(p)
H = 15

# Build all Hecke operators
Bq = {}
Lq = {}
for q in [2, 3, 5, 7, 11, 13]:
    Bq[q] = M.hecke_matrix(q)
    Lq[q] = (q + 1) * identity_matrix(ZZ, H) - Bq[q]

# Build transition Laplacians DL = L_{q'} - L_q
def make_transition(q1, q2):
    DL = Lq[q2] - Lq[q1]
    eigs = sorted([CF(e) for e in DL.change_ring(RF).eigenvalues()],
                  key=lambda x: -abs(x))
    return DL, eigs

def partition_function(eigs, t_complex):
    Z = CF(0)
    for mu in eigs:
        Z += (-t_complex * mu).exp()
    return Z

# ═══════════════════════════════════════════════════════════════════════
# §1 TRANSITION OPERATORS AND THEIR SPECTRA
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 TRANSITION OPERATORS")
print("-" * 60)

transitions = [(2, 3), (3, 5), (5, 7), (7, 11), (11, 13)]
DL_data = {}

for q1, q2 in transitions:
    DL, eigs = make_transition(q1, q2)
    DL_data[(q1, q2)] = eigs
    tr = sum(float(e.real()) for e in eigs)
    print("\n  DL(%d->%d): Tr = %.1f, eigenvalue range [%.3f, %.3f]" %
          (q1, q2, tr, float(min(e.real() for e in eigs)),
           float(max(e.real() for e in eigs))))

# ═══════════════════════════════════════════════════════════════════════
# §2 QUARK MASSES AT FRAMEWORK COMPLEX TIMES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n" + "=" * 72)
print(" §2 QUARK MASSES AT FRAMEWORK COMPLEX TIMES")
print("=" * 72)

# Framework integers
Z_B = 6; sigma1 = 4; S = 5; n_c = 3; beta0 = 11; N_plus = 13
Z_A = 12; rank_E8 = 8; b = 7

# The quark complex times and their Hecke transitions
quark_data = [
    # (name, q1, q2, complex_time, time_label, pdg_mass_MeV)
    ("up",      2, 3,  CF(0, PI/Z_B),                    "i*pi/6",              2.16),
    ("down",    2, 3,  CF(RF(1)/2, PI/sigma1),            "1/2 + i*pi/4",        4.67),
    ("strange", 3, 5,  CF(2*PHI.log(), 0),                "2*ln(phi)",           93.4),
    ("strange", 3, 5,  CF(0, PI/S),                       "i*pi/5 (alt)",        93.4),
    ("strange", 3, 5,  CF(RF(1)/n_c, PI/b),               "1/3 + i*pi/7",        93.4),
    ("charm",   5, 7,  CF(RF(2), 0),                      "q=2 (pure decay)",  1275.0),
    ("charm",   5, 7,  CF(0, PI/n_c),                     "i*pi/3",            1275.0),
    ("charm",   5, 7,  CF(RF(1)/2, PI/S),                 "1/2 + i*pi/5",      1275.0),
    ("bottom",  7, 11, CF(RF(1)/2, 2*PI/n_c),             "1/2 + i*2pi/3",     4180.0),
    ("bottom",  7, 11, CF(RF(rank_E8)*PHI.log(), 0),      "8*ln(phi)",         4180.0),
    ("top",    11, 13, CF(RF(1)/2, PI/2),                  "1/2 + i*pi/2",   172570.0),
]

print("\n  %-10s  %5s  %-22s  %12s  %10s  %8s" % (
    "quark", "q->q'", "complex time", "|Z|*m_e", "PDG", "dev"))
print("  " + "-" * 75)

for name, q1, q2, t_val, t_str, pdg in quark_data:
    eigs = DL_data[(q1, q2)]
    Z = partition_function(eigs, t_val)
    mass = float(abs(Z)) * float(m_e)
    dev = abs(mass - pdg) / pdg * 100
    marker = " <<<" if dev < 5.0 else ""
    print("  %-10s  %d->%-2d  %-22s  %12.3f  %10.1f  %7.2f%%%s" %
          (name, q1, q2, t_str, mass, pdg, dev, marker))

# ═══════════════════════════════════════════════════════════════════════
# §3 SCAN: FIND THE BEST FRAMEWORK-VALUED TIMES AT EACH TRANSITION
# ═══════════════════════════════════════════════════════════════════════
print("\n\n" + "=" * 72)
print(" §3 SCAN FOR BEST FRAMEWORK TIMES")
print("=" * 72)

# For each quark, scan over Re(t) in {0, 1/Z_A, 1/b, 1/Z_B, 1/S, 1/sigma1, 1/n_c, 1/2, 1}
# and Im(t) in {0, pi/Z_A, pi/N+, pi/b, pi/Z_B, pi/S, pi/sigma1, pi/n_c, pi/2, 2pi/3, pi}
# and find which combination gives the closest mass

re_candidates = [
    (0, "0"), (RF(1)/Z_A, "1/12"), (RF(1)/b, "1/7"), (RF(1)/Z_B, "1/6"),
    (RF(1)/S, "1/5"), (RF(1)/sigma1, "1/4"), (RF(1)/n_c, "1/3"),
    (RF(1)/2, "1/2"), (RF(1), "1"), (2*PHI.log(), "2ln(phi)"),
    (PHI.log(), "ln(phi)"), (RF(2), "2"),
]

im_candidates = [
    (0, "0"), (PI/Z_A, "pi/12"), (PI/N_plus, "pi/13"), (PI/b, "pi/7"),
    (PI/Z_B, "pi/6"), (PI/S, "pi/5"), (PI/sigma1, "pi/4"),
    (PI/n_c, "pi/3"), (PI/2, "pi/2"), (2*PI/n_c, "2pi/3"),
    (3*PI/4, "3pi/4"), (PI, "pi"),
]

target_quarks = [
    ("up",      2, 3,    2.16),
    ("down",    2, 3,    4.67),
    ("strange", 3, 5,   93.4),
    ("charm",   5, 7, 1275.0),
    ("bottom",  7, 11, 4180.0),
    ("top",    11, 13, 172570.0),
]

for name, q1, q2, pdg in target_quarks:
    eigs = DL_data[(q1, q2)]
    best_dev = 100.0
    best_re_str = ""
    best_im_str = ""
    best_mass = 0

    for re_val, re_str in re_candidates:
        for im_val, im_str in im_candidates:
            if re_val == 0 and im_val == 0:
                continue  # skip t=0
            t = CF(re_val, im_val)
            Z = partition_function(eigs, t)
            mass = float(abs(Z)) * float(m_e)
            dev = abs(mass - pdg) / pdg * 100
            if dev < best_dev:
                best_dev = dev
                best_re_str = re_str
                best_im_str = im_str
                best_mass = mass

    print("\n  %s (PDG %.1f MeV) at q=%d->%d:" % (name, pdg, q1, q2))
    print("    BEST: t = %s + i*%s" % (best_re_str, best_im_str))
    print("    mass = %.3f MeV, dev = %.2f%%" % (best_mass, best_dev))

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
