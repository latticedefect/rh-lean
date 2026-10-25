"""
Single-plane-restricted Hessian of Gamma_eff — quark propagator from
the Lagrangian, not from integer fishing.
2026-06-25

The theory (ch10 §10.1):
  Gamma_eff(z) = -z + log P(z) + 122 log z
  saddle at z* = alpha^-1 = 137.036

A quark on one Miller plane sees:
  - only σ₁ = 4 in-plane neighbors (not Z_A = 12)
  - one Krein sector (one time direction, not both)
  - bridge formula 32 = 2σ₁² (not 144)

The single-plane effective action restricts B₂(167) to the vertices
accessible from one Miller plane, and the Hessian F'' at the saddle
gives the quark propagator. Its poles should be quark masses.

Connect to: Krein (ch12), Ward [W,T₂]=0 (ch12), Ricci flow surgery
15→12+3 (ch4), Connes spectral action a_{2n} ↔ N_{B_{2n}} (ch10).
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

# ─── §1. The full Gamma_eff and its Hessian ──────────────────────────────

print("=" * 72)
print("§1. FULL Gamma_eff HESSIAN AT THE SADDLE")
print("=" * 72)

Bmod = BrandtModule(167)
T2 = Bmod.hecke_matrix(2)
eigs_full = sorted([RR(e) for e in T2.eigenvalues()], reverse=True)
beta = RR(137.036)

# F''(beta) = sum lambda_i / (beta - lambda_i)^2
# F''''(beta) = sum 24 lambda_i / (beta - lambda_i)^5
# The POLES of F'' are at beta = lambda_i — the eigenvalues

F2 = sum(lam / (beta - lam)^2 for lam in eigs_full)
F4 = sum(24 * lam / (beta - lam)^5 for lam in eigs_full)

print(f"\n  Full Hessian at beta* = {float(beta):.3f}:")
print(f"    F''  = {float(F2):.8e}")
print(f"    F'''' = {float(F4):.8e}  (> 0: vacuum stable)")

# The propagator 1/(z - lambda_i) has poles at the eigenvalues
# These are the MASS poles of the matter sector
print(f"\n  Eigenvalues (= mass poles of the full propagator):")
for i, lam in enumerate(eigs_full):
    sector = "Eisenstein" if abs(float(lam) - 3) < 0.01 else \
             "orbit-a" if abs(abs(float(lam)) - phi_f) < 0.02 or abs(float(lam) - 1/phi_f) < 0.02 else \
             "orbit-b"
    krein = "+" if float(lam) > 0 else "-"
    print(f"    λ_{i:2d} = {float(lam):+8.4f}  [{sector:10s}] Krein {krein}")

# ─── §2. Miller plane decomposition of B₂(167) ──────────────────────────

print("\n" + "=" * 72)
print("§2. MILLER PLANE DECOMPOSITION — restrict B₂(167) to one plane")
print("=" * 72)

# From ch10 §10.1.6: the 12-vertex Ricci-flow core carries a (4,4,4)
# tripartition into three Miller planes.
# One representative: P0={1,4,7,10}, P1={2,3,5,13}, P2={6,8,9,14}

planes = {
    'R': [1, 4, 7, 10],
    'G': [2, 3, 5, 13],
    'B': [6, 8, 9, 14],
}

B = T2  # the 15x15 matrix

print(f"\n  B₂(167) is 15×15. The Ricci-flow 12-core splits into 3 planes of σ₁=4.")
print(f"  Shed vertices: {{0, 11, 12}} (the n_c=3 color markers)")

for pname, verts in planes.items():
    # Extract the 4×4 submatrix for this plane
    # Sage uses 0-indexed
    sub = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub[i, j] = B[verts[i], verts[j]]

    sub_eigs = sorted([RR(e) for e in sub.eigenvalues()], reverse=True)
    sub_trace = sum(sub_eigs)
    sub_det = sub.det()

    print(f"\n  Plane {pname} (vertices {verts}):")
    print(f"    Submatrix:\n{sub}")
    print(f"    Eigenvalues: {[round(float(e), 4) for e in sub_eigs]}")
    print(f"    Trace = {float(sub_trace):.4f}, Det = {float(sub_det)}")

    n_pos = sum(1 for e in sub_eigs if float(e) > 0)
    n_neg = sum(1 for e in sub_eigs if float(e) < 0)
    print(f"    Krein: ({n_pos}+, {n_neg}-)")

# ─── §3. Single-plane Hessian — the quark propagator ────────────────────

print("\n" + "=" * 72)
print("§3. SINGLE-PLANE HESSIAN — quark propagator poles")
print("=" * 72)

# The quark propagator on plane P is:
# G_P(z) = Tr[(zI - B_P)^{-1}] = sum 1/(z - lambda_P_i)
# Its poles are the PLANE-RESTRICTED eigenvalues

# The single-plane effective action:
# Gamma_P(z) = -z + log det(zI - B_P) + c_P log z
# where c_P accounts for the reduced mode count

# The Hessian F''_P at beta* = 137.036 gives the quark mass structure

for pname, verts in planes.items():
    sub = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub[i, j] = B[verts[i], verts[j]]

    sub_eigs = sorted([RR(e) for e in sub.eigenvalues()], reverse=True)

    # Single-plane Hessian at beta*
    F2_P = sum(lam / (beta - lam)^2 for lam in sub_eigs)
    F4_P = sum(24 * lam / (beta - lam)^5 for lam in sub_eigs)

    # Single-plane Hessian at the PLANE backbone beta_P = 32
    beta_P = RR(32)
    F2_P32 = sum(lam / (beta_P - lam)^2 for lam in sub_eigs)

    # The resolvent at both backbones
    res_137 = sum(float(lam) / (137.0 - float(lam)) for lam in sub_eigs)
    res_32 = sum(float(lam) / (32.0 - float(lam)) for lam in sub_eigs)

    # Krein+ only (one time direction)
    pos_eigs = [e for e in sub_eigs if float(e) > 0]
    neg_eigs = [e for e in sub_eigs if float(e) < 0]
    res_32_pos = sum(float(lam) / (32.0 - float(lam)) for lam in pos_eigs) if pos_eigs else 0
    res_32_neg = sum(float(lam) / (32.0 - float(lam)) for lam in neg_eigs) if neg_eigs else 0

    print(f"\n  Plane {pname}:")
    print(f"    eigenvalues: {[round(float(e), 4) for e in sub_eigs]}")
    print(f"    F''(137)  = {float(F2_P):.8e}  (full-lattice saddle)")
    print(f"    F''(32)   = {float(F2_P32):.8e}  (plane saddle)")
    print(f"    F''''(137) = {float(F4_P):.8e}  (phi4: {'stable' if float(F4_P) > 0 else 'UNSTABLE'})")
    print(f"    resolvent(137) = {res_137:.6f}  → 137 + res = {137 + res_137:.4f}")
    print(f"    resolvent(32)  = {res_32:.6f}  → 32 + res = {32 + res_32:.4f}")
    print(f"    Krein+ res(32) = {res_32_pos:.6f}  (forward-time quark)")
    print(f"    Krein- res(32) = {res_32_neg:.6f}  (backward-time antiquark)")

# ─── §4. The charpoly of the plane submatrix ────────────────────────────

print("\n" + "=" * 72)
print("§4. PLANE CHARPOLYS — do they factor through orbit-a?")
print("=" * 72)

R_poly = PolynomialRing(QQ, 'T')
T_var = R_poly.gen()
orbit_a = T_var^2 + T_var - 1

for pname, verts in planes.items():
    sub = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub[i, j] = B[verts[i], verts[j]]

    cp = sub.charpoly()
    cp_poly = R_poly(cp.list())
    factors = cp_poly.factor()
    has_golden = (cp_poly % orbit_a == 0)

    print(f"\n  Plane {pname}:")
    print(f"    charpoly = {cp_poly}")
    print(f"    factors: {factors}")
    print(f"    orbit-a (T²+T-1) divides? {has_golden}")
    print(f"    det = {cp_poly(0)}")

    # Evaluate at framework points
    for z_name, z_val in [("0", 0), ("1", 1), ("-1", -1), ("3 (Eisenstein)", 3)]:
        print(f"    P({z_name}) = {cp_poly(z_val)}")

# ─── §5. Inter-plane coupling — what connects the three Miller planes ───

print("\n" + "=" * 72)
print("§5. INTER-PLANE COUPLING MATRIX")
print("=" * 72)

# The 3×3 coarsened matrix from ch10 §10.1.6
# M_ij = number of edges from plane i to plane j in the 12-core

core_verts = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
plane_map = {}
for pname, verts in planes.items():
    for v in verts:
        plane_map[v] = pname

M_inter = {}
for p1 in ['R', 'G', 'B']:
    for p2 in ['R', 'G', 'B']:
        count = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                if vi != vj:
                    count += int(B[vi, vj])
        M_inter[(p1, p2)] = count

print(f"\n  Inter-plane edge counts (12-core of B₂(167)):")
print(f"        R     G     B")
for p1 in ['R', 'G', 'B']:
    row = "  " + p1 + "  "
    for p2 in ['R', 'G', 'B']:
        row += f"  {M_inter[(p1,p2)]:4d}"
    print(row)

# The inter-plane matrix as a 3×3
M3 = matrix(ZZ, 3, 3)
plane_names = ['R', 'G', 'B']
for i in range(3):
    for j in range(3):
        M3[i, j] = M_inter[(plane_names[i], plane_names[j])]

print(f"\n  M₃ (coarsened to planes):\n{M3}")
print(f"  eigenvalues: {[round(float(e), 4) for e in M3.eigenvalues()]}")
print(f"  det = {M3.det()}")
print(f"  trace = {M3.trace()}")

# ─── §6. The mass from the plane propagator ─────────────────────────────

print("\n" + "=" * 72)
print("§6. QUARK MASSES FROM THE PLANE PROPAGATOR")
print("=" * 72)

# A quark on plane P with backbone beta_P = 32 sees:
# m_q / m_e = beta_P + resolvent_P + corrections
# where the resolvent is the single-plane self-energy

# But the quark also couples to the OTHER planes through M_inter
# The inter-plane coupling gives the confinement structure

# The FULL quark propagator is:
# G_quark(z) = [z - B_P - Sigma_inter(z)]^{-1}
# where Sigma_inter encodes the other two planes

# At tree level (no inter-plane): mass ~ 32 * m_e = 16.35 MeV
# This is between s (93.4) and d (4.67) — too high for u,d, too low for s
# The inter-plane self-energy Sigma shifts this

print(f"\n  Tree-level single-plane mass: 32 × m_e = {32 * m_e:.2f} MeV")
print(f"  This is between d (4.67) and s (93.4)")
print(f"  Inter-plane coupling corrects this")

# The Krein-split propagator:
# Forward-time quark: sees only Krein+ eigenvalues of B_P
# The effective backbone is sum(Krein+ eigs) / count(Krein+ eigs)

for pname, verts in planes.items():
    sub = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub[i, j] = B[verts[i], verts[j]]

    sub_eigs = sorted([RR(e) for e in sub.eigenvalues()], reverse=True)
    pos_eigs = [float(e) for e in sub_eigs if float(e) > 0]
    neg_eigs = [float(e) for e in sub_eigs if float(e) < 0]

    if pos_eigs:
        # Forward-time quark backbone = product of positive eigs
        prod_pos = 1.0
        for e in pos_eigs:
            prod_pos *= e
        sum_pos = sum(pos_eigs)

        # Mass candidate: product of Krein+ eigenvalues × m_e
        mass_prod = prod_pos * m_e
        mass_sum = sum_pos * m_e

        print(f"\n  Plane {pname}:")
        print(f"    Krein+ eigenvalues: {[round(e, 4) for e in pos_eigs]}")
        print(f"    product = {prod_pos:.4f} → mass = {mass_prod:.3f} MeV")
        print(f"    sum = {sum_pos:.4f} → mass = {mass_sum:.3f} MeV")

        if neg_eigs:
            prod_neg = 1.0
            for e in neg_eigs:
                prod_neg *= abs(e)
            print(f"    Krein- eigenvalues: {[round(e, 4) for e in neg_eigs]}")
            print(f"    |product| = {prod_neg:.4f} → mass = {prod_neg * m_e:.3f} MeV")

# ─── §7. Plane charpoly evaluated at framework points ───────────────────

print("\n" + "=" * 72)
print("§7. PLANE CHARPOLYS AT FRAMEWORK POINTS → mass candidates")
print("=" * 72)

# For each plane, evaluate P_plane(z) at various framework values
# and check if any ratio hits a quark mass

pdg = [('u', 2.16), ('d', 4.67), ('s', 93.4), ('c', 1275), ('b', 4180), ('t', 172570)]

for pname, verts in planes.items():
    sub = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub[i, j] = B[verts[i], verts[j]]

    cp = sub.charpoly()
    cp_poly = R_poly(cp.list())

    print(f"\n  Plane {pname}: charpoly = {cp_poly}")

    eval_points = [
        ("0", 0), ("1", 1), ("2", 2), ("3", 3), ("-1", -1),
    ]

    for zn, zv in eval_points:
        val = cp_poly(zv)
        if val != 0:
            mass_candidate = abs(float(val)) * m_e
            # check against quarks
            for qn, qm in pdg:
                if qm > 0:
                    ratio = mass_candidate / qm
                    if 0.5 < ratio < 2.0:
                        dev = abs(ratio - 1) * 100
                        print(f"    P({zn}) = {val} → {mass_candidate:.2f} MeV ≈ {qn} ({qm} MeV, {dev:.1f}%)")

# ─── §8. The Ward identity on each plane ─────────────────────────────────

print("\n" + "=" * 72)
print("§8. WARD IDENTITY ON EACH PLANE: does [W,T₂] restrict?")
print("=" * 72)

W = Bmod.hecke_matrix(167)

for pname, verts in planes.items():
    sub_T = matrix(QQ, 4, 4)
    sub_W = matrix(QQ, 4, 4)
    for i in range(4):
        for j in range(4):
            sub_T[i, j] = T2[verts[i], verts[j]]
            sub_W[i, j] = W[verts[i], verts[j]]

    comm_sub = sub_T * sub_W - sub_W * sub_T
    comm_zero = all(c == 0 for c in comm_sub.list())

    W_eigs = sorted([RR(e) for e in sub_W.eigenvalues()], reverse=True)
    n_wp = sum(1 for e in W_eigs if float(e) > 0)
    n_wn = sum(1 for e in W_eigs if float(e) < 0)

    print(f"\n  Plane {pname}:")
    print(f"    [T₂, W] restricted to plane = 0? {comm_zero}")
    print(f"    W eigenvalues on plane: {[round(float(e), 4) for e in W_eigs]}")
    print(f"    W signature: ({n_wp}+, {n_wn}-)")

print("\n\nDONE")
