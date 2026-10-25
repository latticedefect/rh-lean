"""
The actual inter-plane block matrices B|_{R→G}, B|_{R→B}, B|_{G→B}.
2026-06-25

NOT the coarsened counts — the full 4×4 directed transition matrices
between Miller planes, with singular values, directed asymmetry, and
Atkin-Lehner reflection structure.
"""

import math
from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
W = BrandtModule(167).hecke_matrix(167)

planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}
plane_names = ['R', 'G', 'B']
phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

# ─── §1. The 4×4 inter-plane block matrices ─────────────────────────────

print("=" * 72)
print("§1. INTER-PLANE BLOCK MATRICES B|_{P→Q}")
print("=" * 72)

blocks = {}
for p1 in plane_names:
    for p2 in plane_names:
        bl = matrix(QQ, 4, 4)
        for i in range(4):
            for j in range(4):
                bl[i, j] = B[planes[p1][i], planes[p2][j]]
        blocks[(p1, p2)] = bl

        if p1 != p2:
            print(f"\n  B|_{{{p1}→{p2}}} (rows={planes[p1]}, cols={planes[p2]}):")
            print(f"  {bl}")
            print(f"    rank = {bl.rank()}")
            print(f"    sum = {sum(bl.list())}")

            # Singular values
            sv = (bl.transpose() * bl).eigenvalues()
            sv_real = sorted([math.sqrt(max(0, float(s))) for s in sv], reverse=True)
            print(f"    singular values: {[round(s, 4) for s in sv_real]}")

            # The DIRECTED asymmetry: B|_{P→Q} vs B|_{Q→P}
            bl_rev = blocks.get((p2, p1))
            if bl_rev is not None:
                asym = bl - bl_rev.transpose()
                asym_norm = math.sqrt(sum(float(x)^2 for x in asym.list()))
                print(f"    ||B_{{PQ}} - B_{{QP}}^T|| = {asym_norm:.4f}")

# ─── §2. Directed asymmetry ─────────────────────────────────────────────

print("\n" + "=" * 72)
print("§2. DIRECTED ASYMMETRY — prograde vs retrograde")
print("=" * 72)

for p1 in plane_names:
    for p2 in plane_names:
        if p1 >= p2:
            continue
        fwd = blocks[(p1, p2)]
        bwd = blocks[(p2, p1)]
        sym = (fwd + bwd.transpose()) / 2
        asym = (fwd - bwd.transpose()) / 2

        print(f"\n  {p1}↔{p2}:")
        print(f"    forward  B|_{{{p1}→{p2}}}:\n{fwd}")
        print(f"    backward B|_{{{p2}→{p1}}}:\n{bwd}")
        print(f"    symmetric  (fwd + bwd^T)/2:\n{sym}")
        print(f"    antisymmetric (fwd - bwd^T)/2:\n{asym}")
        print(f"    asym nonzero entries: {sum(1 for x in asym.list() if x != 0)}")

        sym_eigs = sorted([RR(e) for e in (sym.transpose()*sym).eigenvalues()], reverse=True)
        print(f"    symmetric singular values²: {[round(float(e), 4) for e in sym_eigs]}")

# ─── §3. Atkin-Lehner W on each block ───────────────────────────────────

print("\n" + "=" * 72)
print("§3. ATKIN-LEHNER W RESTRICTED TO INTER-PLANE BLOCKS")
print("=" * 72)

W_blocks = {}
for p1 in plane_names:
    for p2 in plane_names:
        bl = matrix(QQ, 4, 4)
        for i in range(4):
            for j in range(4):
                bl[i, j] = W[planes[p1][i], planes[p2][j]]
        W_blocks[(p1, p2)] = bl

# W on each plane (diagonal blocks)
for p in plane_names:
    wb = W_blocks[(p, p)]
    print(f"\n  W|_{{{p}×{p}}} (within plane):")
    print(f"  {wb}")
    w_eigs = sorted([RR(e) for e in wb.eigenvalues()], reverse=True)
    print(f"    eigenvalues: {[round(float(e), 4) for e in w_eigs]}")

# W on inter-plane blocks
for p1 in plane_names:
    for p2 in plane_names:
        if p1 >= p2:
            continue
        wb = W_blocks[(p1, p2)]
        print(f"\n  W|_{{{p1}→{p2}}} (inter-plane):")
        print(f"  {wb}")
        print(f"    sum = {sum(wb.list())}")

# ─── §4. Products and compositions of inter-plane blocks ────────────────

print("\n" + "=" * 72)
print("§4. BLOCK PRODUCTS — the meson propagator B_{PQ} · B_{QP}")
print("=" * 72)

for p1 in plane_names:
    for p2 in plane_names:
        if p1 >= p2:
            continue
        fwd = blocks[(p1, p2)]
        bwd = blocks[(p2, p1)]

        # Meson = go out (quark) and come back (antiquark)
        meson = fwd * bwd
        print(f"\n  MESON {p1}→{p2}→{p1}: B|_{{{p1}→{p2}}} · B|_{{{p2}→{p1}}}")
        print(f"  {meson}")
        print(f"    trace = {meson.trace()}")
        print(f"    det = {meson.det()}")
        eigs = sorted([RR(e) for e in meson.eigenvalues()], reverse=True)
        print(f"    eigenvalues: {[round(float(e), 4) for e in eigs]}")

        # The BARYON: go through all three planes
        # P1 → P2 → P3 → P1
        p3 = [p for p in plane_names if p != p1 and p != p2][0]
        baryon = blocks[(p1, p2)] * blocks[(p2, p3)] * blocks[(p3, p1)]
        print(f"\n  BARYON {p1}→{p2}→{p3}→{p1}: three-plane circuit")
        print(f"  {baryon}")
        print(f"    trace = {baryon.trace()}")
        print(f"    det = {baryon.det()}")
        baryon_eigs = sorted([RR(e) for e in baryon.eigenvalues()], reverse=True)
        print(f"    eigenvalues: {[round(float(e), 4) for e in baryon_eigs]}")

# ─── §5. The full 12×12 inter-plane operator ────────────────────────────

print("\n" + "=" * 72)
print("§5. THE FULL 12×12 CORE OPERATOR — spectrum and structure")
print("=" * 72)

# Build the 12×12 submatrix on the core vertices
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
B_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        B_core[i, j] = B[core[i], core[j]]

print(f"\n  B₂(167) restricted to 12-core:")
print(f"    trace = {B_core.trace()}")
print(f"    det = {B_core.det()}")

core_eigs = sorted([RR(e) for e in B_core.eigenvalues()], reverse=True)
print(f"    eigenvalues: {[round(float(e), 4) for e in core_eigs]}")

n_pos = sum(1 for e in core_eigs if float(e) > 0)
n_neg = sum(1 for e in core_eigs if float(e) < 0)
n_zero = sum(1 for e in core_eigs if abs(float(e)) < 1e-10)
print(f"    Krein: ({n_pos}+, {n_neg}-, {n_zero} zero)")

# Charpoly
R_poly = PolynomialRing(QQ, 'T')
T_var = R_poly.gen()
cp_core = R_poly(B_core.charpoly().list())
orbit_a = T_var^2 + T_var - 1
has_golden = (cp_core % orbit_a == 0)
print(f"    orbit-a (T²+T-1) divides core charpoly? {has_golden}")
if has_golden:
    Qb_core = cp_core // orbit_a
    print(f"    core orbit-b factor degree: {Qb_core.degree()}")
    print(f"    core Q_b'(1) = {Qb_core.derivative()(1)}")

# W on core
W_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        W_core[i, j] = W[core[i], core[j]]

comm_core = B_core * W_core - W_core * B_core
print(f"    [B_core, W_core] = 0? {all(c == 0 for c in comm_core.list())}")

# ─── §6. Quark mass candidates from block singular values ───────────────

print("\n" + "=" * 72)
print("§6. QUARK MASS CANDIDATES FROM BLOCK SINGULAR VALUES")
print("=" * 72)

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275), ('b', 4180), ('t', 172570)]

# Collect all singular values from all inter-plane blocks
all_sv = []
for p1 in plane_names:
    for p2 in plane_names:
        if p1 == p2:
            continue
        bl = blocks[(p1, p2)]
        sv_sq = sorted([max(0, float(e)) for e in (bl.transpose()*bl).eigenvalues()], reverse=True)
        svs = [math.sqrt(s) for s in sv_sq if s > 0.001]
        for s in svs:
            all_sv.append((s, f"{p1}→{p2}"))

# Collect all meson eigenvalues
all_meson = []
for p1 in plane_names:
    for p2 in plane_names:
        if p1 >= p2:
            continue
        meson = blocks[(p1, p2)] * blocks[(p2, p1)]
        meigs = [float(e) for e in meson.eigenvalues() if abs(float(e)) > 0.001]
        for e in meigs:
            all_meson.append((e, f"{p1}↔{p2}"))

# Collect all baryon eigenvalues
all_baryon = []
for p1_idx in range(3):
    p1 = plane_names[p1_idx]
    p2 = plane_names[(p1_idx+1) % 3]
    p3 = plane_names[(p1_idx+2) % 3]
    baryon = blocks[(p1, p2)] * blocks[(p2, p3)] * blocks[(p3, p1)]
    beigs = [float(e) for e in baryon.eigenvalues() if abs(float(e)) > 0.001]
    for e in beigs:
        all_baryon.append((e, f"{p1}→{p2}→{p3}"))

print(f"\n  Block singular values:")
for sv, label in sorted(all_sv, reverse=True):
    print(f"    {sv:.4f}  ({label})")

print(f"\n  Meson eigenvalues (B_PQ · B_QP):")
for e, label in sorted(all_meson, key=lambda x: -abs(x[0])):
    mass = abs(e) * m_e
    print(f"    {e:+8.4f}  ({label})  → {mass:.3f} MeV")

print(f"\n  Baryon eigenvalues (B_PQ · B_QR · B_RP):")
for e, label in sorted(all_baryon, key=lambda x: -abs(x[0])):
    mass = abs(e) * m_e
    print(f"    {e:+8.4f}  ({label})  → {mass:.3f} MeV")

print("\n\nDONE")
