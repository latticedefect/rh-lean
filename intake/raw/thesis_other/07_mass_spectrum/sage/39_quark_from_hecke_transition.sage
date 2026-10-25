"""
What IS a quark — the Hecke transition from q=2 to q=3.
2026-06-25

A quark is the excitation at the boundary where in-plane coupling
jumps from zero (q=2, EM, confined) to nonzero (q=3, strong, free).
The mass is the energy cost of this transition.

This script computes the TRANSITION OPERATOR B₃ - B₂ (the difference
between the strong and EM Hecke operators) and extracts quark properties
from its spectrum, inter-plane structure, and projections.
"""

import math
from sage.all import *

m_e = 0.51099895
phi_f = (1 + math.sqrt(5)) / 2
Bmod = BrandtModule(167)
B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)

planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}
plane_names = ['R', 'G', 'B']
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed = [0, 11, 12]

plane_of = {}
for pn, verts in planes.items():
    for v in verts:
        plane_of[v] = pn

R_poly = PolynomialRing(QQ, 'T')
T_var = R_poly.gen()

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("§1. THE TRANSITION OPERATOR: Delta = B₃ - B₂")
print("    This is what CHANGES when you go from EM to strong.")
print("    A quark IS this change.")
print("=" * 80)

Delta = B3 - B2

print(f"\n  Delta = B₃ - B₂:")
print(f"  {Delta}")

Delta_eigs = sorted([RR(e) for e in Delta.eigenvalues()], reverse=True)
print(f"\n  eigenvalues: {[round(float(e), 4) for e in Delta_eigs]}")
print(f"  trace = {int(Delta.trace())}")
print(f"  det = {int(Delta.det())}")
print(f"  rank = {Delta.rank()}")

n_pos = sum(1 for e in Delta_eigs if float(e) > 0)
n_neg = sum(1 for e in Delta_eigs if float(e) < 0)
n_zero = sum(1 for e in Delta_eigs if abs(float(e)) < 1e-10)
print(f"  Krein: ({n_pos}⁺, {n_neg}⁻, {n_zero} zero)")

# Charpoly
Delta_cp = R_poly(Delta.charpoly().list())
print(f"\n  charpoly: {Delta_cp}")
orbit_a = T_var**2 + T_var - 1
has_golden = (Delta_cp % orbit_a == 0)
print(f"  orbit-a divides? {has_golden}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§2. DELTA EDGE CENSUS — what the transition adds/removes")
print("=" * 80)

intra_delta = 0
inter_delta = 0
for i in core:
    for j in core:
        if i == j:
            continue
        val = int(Delta[i, j])
        if val == 0:
            continue
        if plane_of[i] == plane_of[j]:
            intra_delta += val
        else:
            inter_delta += val

print(f"\n  In-plane edges ADDED by transition: {intra_delta}")
print(f"  Between-plane edges ADDED: {inter_delta}")
print(f"  (B₂ had: 0 in-plane, 32 between)")
print(f"  (B₃ has: 10 in-plane, 26 between)")
print(f"  (Delta: +{intra_delta} in-plane, {inter_delta} between)")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§3. DELTA ON THE CORE — the 12×12 transition")
print("=" * 80)

Delta_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        Delta_core[i, j] = Delta[core[i], core[j]]

core_eigs = sorted([RR(e) for e in Delta_core.eigenvalues()], reverse=True)
print(f"\n  Delta_core eigenvalues: {[round(float(e), 4) for e in core_eigs]}")
print(f"  trace = {int(Delta_core.trace())}")
print(f"  det = {int(Delta_core.det())}")

core_cp = R_poly(Delta_core.charpoly().list())
has_golden_core = (core_cp % orbit_a == 0)
print(f"  orbit-a divides core Delta charpoly? {has_golden_core}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§4. THE INTER-PLANE TRANSITION — M₁(Delta)")
print("=" * 80)

M1_Delta = matrix(QQ, 3, 3)
for i_idx, p1 in enumerate(plane_names):
    for j_idx, p2 in enumerate(plane_names):
        s = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                s += Delta[vi, vj]
        M1_Delta[i_idx, j_idx] = s

print(f"\n  M₁(Delta) = M₁(B₃) - M₁(B₂):")
print(f"  {M1_Delta}")
M1_Delta_eigs = sorted(M1_Delta.eigenvalues(), reverse=True)
print(f"  eigenvalues: {[round(float(e), 4) for e in M1_Delta_eigs]}")
print(f"  trace = {int(M1_Delta.trace())}")
print(f"  det = {int(M1_Delta.det())}")

# Compare with M₁(B₂) and M₁(B₃) individually
M1_B2 = matrix(QQ, 3, 3)
M1_B3 = matrix(QQ, 3, 3)
for i_idx, p1 in enumerate(plane_names):
    for j_idx, p2 in enumerate(plane_names):
        s2 = s3 = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                s2 += B2[vi, vj]
                s3 += B3[vi, vj]
        M1_B2[i_idx, j_idx] = s2
        M1_B3[i_idx, j_idx] = s3

print(f"\n  M₁(B₂): trace={int(M1_B2.trace())}, det={int(M1_B2.det())}, eigs={sorted([int(e) for e in M1_B2.eigenvalues()], reverse=True)}")
print(f"  M₁(B₃): trace={int(M1_B3.trace())}, det={int(M1_B3.det())}")
print(f"  M₁(Δ):  trace={int(M1_Delta.trace())}, det={int(M1_Delta.det())}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§5. THE TRANSITION WALK COUNTS")
print("=" * 80)

# Walk counts of Delta = B₃ - B₂
for k in range(1, 7):
    sk = int((Delta**k).trace())
    sk_core = int((Delta_core**k).trace())
    print(f"  σ_{k}(Δ) = {sk},  σ_{k}(Δ_core) = {sk_core}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§6. THE TRANSITION BLOCK MATRICES — what opens at each plane pair")
print("=" * 80)

for p1 in plane_names:
    for p2 in plane_names:
        bl = matrix(QQ, 4, 4)
        for i in range(4):
            for j in range(4):
                bl[i, j] = Delta[planes[p1][i], planes[p2][j]]
        total = sum(int(x) for x in bl.list())
        if total != 0 or p1 != p2:
            tag = "IN-PLANE TRANSITION" if p1 == p2 else "between transition"
            sv_sq = sorted([max(0, float(e)) for e in (bl.transpose()*bl).eigenvalues()], reverse=True)
            svs = [math.sqrt(s) for s in sv_sq]
            print(f"\n  Δ|_{{{p1}→{p2}}} ({tag}, sum={total}):")
            print(f"  {bl}")
            if p1 != p2:
                print(f"    sv: {[round(s, 4) for s in svs]}")
                print(f"    rank = {bl.rank()}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§7. THE QUARK AS TRANSITION — physical content")
print("=" * 80)

# The Perron eigenvalue of Delta
perron_delta = float(max(Delta_eigs))
print(f"\n  Perron eigenvalue of Δ = {perron_delta:.4f}")
print(f"  This is the COST of the EM→strong transition = q=3 minus q=2 = 1")
print(f"  Perron(B₃) - Perron(B₂) = 4 - 3 = 1 (exact)")

# The gap of Delta
delta_gap = perron_delta - float(Delta_eigs[1])
print(f"  Gap of Δ = {delta_gap:.4f}")

# The Hecke relation: T₃ = T₂² - 2I (since 3 is the next prime after 2)
# Check: does B₃ = B₂² - 2I?
B2_sq = B2 * B2
check = B3 - (B2_sq - 2 * matrix.identity(ZZ, 15))
is_hecke = all(c == 0 for c in check.list())
print(f"\n  Hecke relation B₃ = B₂² - 2I? {is_hecke}")
if not is_hecke:
    # Try the correct Hecke relation: T_3 = T_2 * T_3 ... no
    # The Hecke relation for prime ℓ not dividing N: T_ℓ is independent
    # For ℓ = 3, p = 167: T_3 is an independent Hecke operator
    print(f"  (3 is a separate prime from 2 — no simple Hecke relation)")
    print(f"  B₂² - 2I trace = {int((B2_sq - 2*matrix.identity(ZZ,15)).trace())}")
    print(f"  B₃ trace = {int(B3.trace())}")
    # But we can check: Delta = B₃ - B₂ vs B₂² - B₂ - 2I
    Delta_alt = B2_sq - B2 - 2 * matrix.identity(ZZ, 15)
    check_alt = Delta - Delta_alt
    is_alt = all(c == 0 for c in check_alt.list())
    print(f"  Δ = B₂² - B₂ - 2I? {is_alt}")
    if not is_alt:
        print(f"  B₂² - B₂ - 2I trace = {int(Delta_alt.trace())}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§8. WHAT THE TRANSITION EIGENVALUES TELL US")
print("=" * 80)

# Sort eigenvalues and identify
print(f"\n  All 15 eigenvalues of Δ = B₃ - B₂:")
for i, e in enumerate(Delta_eigs):
    ev = float(e)
    mass = abs(ev) * m_e
    match = ""
    # Check B₂ and B₃ eigenvalues at this index
    B2_eigs = sorted([float(x) for x in B2.eigenvalues()], reverse=True)
    B3_eigs = sorted([float(x) for x in B3.eigenvalues()], reverse=True)
    print(f"    Δ_{i:2d} = {ev:+8.4f}  |Δ|×m_e = {mass:.3f} MeV")

# The trace of Delta
print(f"\n  Tr(Δ) = Tr(B₃) - Tr(B₂) = {int(B3.trace())} - {int(B2.trace())} = {int(Delta.trace())}")
print(f"  = σ₁(B₃) - σ₁(B₂) = 6 - 4 = 2 = σ₁^(b) = q")

# Tr(Delta²)
delta_sq_tr = int((Delta*Delta).trace())
print(f"\n  Tr(Δ²) = {delta_sq_tr}")
print(f"  = Tr(B₃²) + Tr(B₂²) - 2Tr(B₂B₃)")
b2b3_tr = int((B2*B3).trace())
print(f"  Tr(B₂B₃) = {b2b3_tr}")
print(f"  Check: 72 + 50 - 2×{b2b3_tr} = {72 + 50 - 2*b2b3_tr} = Tr(Δ²)? {72 + 50 - 2*b2b3_tr == delta_sq_tr}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§9. THE IN-PLANE TRANSITION MATRICES — what opens for quarks")
print("=" * 80)

# The in-plane part of Delta (what the transition ADDS within each plane)
for pn in plane_names:
    sub = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub[i, j] = Delta[planes[pn][i], planes[pn][j]]
    sub_eigs = sorted([float(e) for e in sub.eigenvalues()], reverse=True)
    sub_trace = int(sub.trace())
    if sub_trace != 0 or any(abs(e) > 0.001 for e in sub_eigs):
        print(f"\n  Δ in-plane {pn}:")
        print(f"  {sub}")
        print(f"    eigs = {[round(e, 4) for e in sub_eigs]}")
        print(f"    trace = {sub_trace}")

        # These eigenvalues are what OPENS at q=3 that was zero at q=2
        for e in sub_eigs:
            if abs(e) > 0.001:
                mass = abs(e) * m_e
                print(f"    |{round(e,4)}| × m_e = {mass:.3f} MeV")

print("\n" + "=" * 80)
print("§10. QUARK MASS FROM THE TRANSITION COST")
print("=" * 80)

# The M₁ trace of Delta = 14 = H(167) - 1 = dim G₂
# The M₁ det of Delta
print(f"\n  M₁(Δ) trace = {int(M1_Delta.trace())}")
print(f"  = M₁(B₃) trace - M₁(B₂) trace = 15 - 1 = 14 = dim G₂")
print(f"  The transition cost at the inter-plane level IS dim G₂ = genus(X₀(167))")

print(f"\n  Tr(B₂·B₃) = {b2b3_tr}")
print(f"  This is the cross-Hecke trace = how B₂ and B₃ couple")

# The commutator [B₂, B₃]
comm = B2 * B3 - B3 * B2
comm_zero = all(c == 0 for c in comm.list())
print(f"\n  [B₂, B₃] = 0? {comm_zero}")
if not comm_zero:
    comm_norm = max(abs(int(c)) for c in comm.list())
    print(f"  max|[B₂,B₃]| = {comm_norm}")
    print(f"  B₂ and B₃ do NOT commute — the EM and strong forces INTERACT")
    comm_tr = int(comm.trace())
    print(f"  Tr([B₂,B₃]) = {comm_tr}")

print("\nDONE")
