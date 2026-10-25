"""
B₃(167) inter-plane block analysis — the STRONG condensate quark propagator.
2026-06-25

Quarks live in the strong condensate (q=3), not EM (q=2).
B₃(167) is the 3-isogeny Hecke operator — 4-regular (not 3-regular like B₂).
Its Banach fixed point gives α_s = 1/√72 (ch9 §9.3).
Its mass gap (√3−1)² IS the Yang-Mills gap (ch15 §15.1).

Does B₃'s inter-plane structure give quark masses?
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

Bmod = BrandtModule(167)
B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)

planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}
plane_names = ['R', 'G', 'B']
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed = [0, 11, 12]

# ─── §1. B₃(167) basic properties ───────────────────────────────────────

print("=" * 72)
print("§1. B₃(167) BASIC PROPERTIES")
print("=" * 72)

eigs_B3 = sorted([RR(e) for e in B3.eigenvalues()], reverse=True)
n_pos = sum(1 for e in eigs_B3 if float(e) > 0)
n_neg = sum(1 for e in eigs_B3 if float(e) < 0)

print(f"\n  B₃(167) is {B3.nrows()}×{B3.ncols()}")
print(f"  trace = {int(B3.trace())}  (should be q+1 × H = ... no, trace = Tr(T₃))")
print(f"  det = {int(B3.det())}")
print(f"  Tr(B₃²) = {int((B3*B3).trace())}  (should be 72 = α_s⁻²)")

print(f"\n  Eigenvalues:")
for i, e in enumerate(eigs_B3):
    print(f"    λ_{i:2d} = {float(e):+8.4f}")

print(f"\n  Krein: ({n_pos}⁺, {n_neg}⁻), index = {n_pos - n_neg}")
print(f"  Perron eigenvalue = {float(eigs_B3[0]):.4f}  (should be q+1 = 4)")

# Walk counts
for k in range(1, 7):
    sigma_k = int((B3^k).trace())
    print(f"  σ_{k}(B₃) = {sigma_k}")

# ─── §2. In-plane vs between-plane edges on B₃ ──────────────────────────

print("\n" + "=" * 72)
print("§2. IN-PLANE VS BETWEEN-PLANE EDGES ON B₃")
print("=" * 72)

plane_of = {}
for pn, verts in planes.items():
    for v in verts:
        plane_of[v] = pn

intra = 0
inter = 0
core_shed = 0
shed_core = 0
shed_shed = 0

for i in range(15):
    for j in range(15):
        val = int(B3[i, j])
        if val == 0 or i == j:
            continue
        if i in shed or j in shed:
            if i in shed and j in shed:
                shed_shed += val
            elif i in shed:
                shed_core += val
            else:
                core_shed += val
        else:
            pi = plane_of[i]
            pj = plane_of[j]
            if pi == pj:
                intra += val
            else:
                inter += val

print(f"\n  Edge census on B₃(167):")
print(f"    IN-PLANE (same Miller plane):  {intra}")
print(f"    BETWEEN-PLANE (different):     {inter}")
print(f"    core→shed:                     {core_shed}")
print(f"    shed→core:                     {shed_core}")
print(f"    shed↔shed:                     {shed_shed}")

# Self-loops
print(f"\n  Self-loops B₃[i,i]:")
for i in range(15):
    val = int(B3[i, i])
    if val != 0:
        loc = 'shed' if i in shed else f'core plane {plane_of.get(i, "?")}'
        print(f"    B₃[{i},{i}] = {val}  ({loc})")

# ─── §3. The inter-plane block matrices of B₃ ───────────────────────────

print("\n" + "=" * 72)
print("§3. INTER-PLANE BLOCK MATRICES OF B₃")
print("=" * 72)

blocks_B3 = {}
for p1 in plane_names:
    for p2 in plane_names:
        bl = matrix(QQ, 4, 4)
        for i in range(4):
            for j in range(4):
                bl[i, j] = B3[planes[p1][i], planes[p2][j]]
        blocks_B3[(p1, p2)] = bl

for p1 in plane_names:
    for p2 in plane_names:
        bl = blocks_B3[(p1, p2)]
        total = sum(int(x) for x in bl.list())
        if p1 == p2:
            tag = "IN-PLANE"
        else:
            tag = "between"
            sv_sq = sorted([max(0, float(e)) for e in (bl.transpose()*bl).eigenvalues()], reverse=True)
            svs = [math.sqrt(s) for s in sv_sq]

        print(f"\n  B₃|_{{{p1}→{p2}}} ({tag}, sum={total}):")
        print(f"  {bl}")
        if p1 != p2:
            print(f"    singular values: {[round(s, 4) for s in svs]}")
            print(f"    rank = {bl.rank()}")

# ─── §4. The coarsened M₁(B₃) — eigenvalues ────────────────────────────

print("\n" + "=" * 72)
print("§4. COARSENED M₁(B₃) — the strong inter-plane coupling matrix")
print("=" * 72)

M1_B3 = matrix(QQ, 3, 3)
for i, p1 in enumerate(plane_names):
    for j, p2 in enumerate(plane_names):
        M1_B3[i, j] = sum(int(x) for x in blocks_B3[(p1, p2)].list())

print(f"\n  M₁(B₃) =\n{M1_B3}")
M1_B3_eigs = sorted([RR(e) for e in M1_B3.eigenvalues()], reverse=True)
print(f"  eigenvalues: {[round(float(e), 4) for e in M1_B3_eigs]}")
print(f"  trace = {int(M1_B3.trace())}")
print(f"  det = {int(M1_B3.det())}")

# Compare with B₂'s M₁
M1_B2 = matrix(QQ, 3, 3)
for i, p1 in enumerate(plane_names):
    for j, p2 in enumerate(plane_names):
        total = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                total += B2[vi, vj]
        M1_B2[i, j] = total

M1_B2_eigs = sorted([RR(e) for e in M1_B2.eigenvalues()], reverse=True)

print(f"\n  COMPARISON:")
print(f"    M₁(B₂) eigenvalues: {[round(float(e), 4) for e in M1_B2_eigs]}  = {{β₀, −σ₁, −Z_B}}")
print(f"    M₁(B₃) eigenvalues: {[round(float(e), 4) for e in M1_B3_eigs]}")

# ─── §5. Meson and baryon circuits on B₃ ────────────────────────────────

print("\n" + "=" * 72)
print("§5. MESON AND BARYON CIRCUITS ON B₃")
print("=" * 72)

for p1 in plane_names:
    for p2 in plane_names:
        if p1 >= p2:
            continue
        fwd = blocks_B3[(p1, p2)]
        bwd = blocks_B3[(p2, p1)]
        meson = fwd * bwd
        meigs = sorted([float(e) for e in meson.eigenvalues()], reverse=True)
        print(f"\n  STRONG MESON {p1}↔{p2}: B₃|_{{PQ}} · B₃|_{{QP}}")
        print(f"    trace = {int(meson.trace())}, det = {int(meson.det())}")
        print(f"    eigenvalues: {[round(e, 4) for e in meigs]}")

# Baryon
for start_idx in range(1):
    p1 = plane_names[0]
    p2 = plane_names[1]
    p3 = plane_names[2]
    baryon = blocks_B3[(p1, p2)] * blocks_B3[(p2, p3)] * blocks_B3[(p3, p1)]
    beigs = sorted([float(e) for e in baryon.eigenvalues()], reverse=True)
    print(f"\n  STRONG BARYON {p1}→{p2}→{p3}→{p1}:")
    print(f"    trace = {int(baryon.trace())}, det = {int(baryon.det())}")
    print(f"    eigenvalues: {[round(e, 4) for e in beigs]}")

# ─── §6. B₃ resolvent at strong backbone ────────────────────────────────

print("\n" + "=" * 72)
print("§6. B₃ RESOLVENT AT STRONG BACKBONE")
print("=" * 72)

alpha_s_inv = math.sqrt(72)
for beta_name, beta_val in [("α_s⁻¹=√72", alpha_s_inv),
                             ("q+1=4", 4.0),
                             ("Z_A=12", 12.0),
                             ("α⁻¹=137", 137.0)]:
    res = sum(float(lam) / (beta_val - float(lam))
              for lam in eigs_B3 if abs(beta_val - float(lam)) > 0.001)
    print(f"\n  Resolvent at β = {beta_name}:")
    print(f"    Tr[B₃(βI−B₃)⁻¹] = {res:.6f}")
    print(f"    β + resolvent = {beta_val + res:.6f}")

# ─── §7. The key comparison: B₂ vs B₃ inter-plane structure ────────────

print("\n" + "=" * 72)
print("§7. B₂ vs B₃ INTER-PLANE STRUCTURE — side by side")
print("=" * 72)

# Compute B₂ edge census fresh for honest comparison
intra_B2 = 0
inter_B2 = 0
for i in core:
    for j in core:
        if i == j:
            continue
        val = int(B2[i, j])
        if val == 0:
            continue
        if plane_of[i] == plane_of[j]:
            intra_B2 += val
        else:
            inter_B2 += val

print(f"  B₂ (EM, q=2, 3-regular) — computed fresh:")
print(f"    In-plane edges:  {intra_B2}")
print(f"    Between-plane:   {inter_B2}")
print(f"    M₁(B₂) eigs:    {[round(float(e), 4) for e in M1_B2_eigs]}")
print(f"    M₁(B₂) trace:   {int(M1_B2.trace())}")
print(f"    M₁(B₂) det:     {int(M1_B2.det())}")

print(f"\n  B₃ (strong, q=3, 4-regular) — computed fresh:")
print(f"    In-plane edges:  {intra}")
print(f"    Between-plane:   {inter}")
print(f"    M₁(B₃) eigs:    {[round(float(e), 4) for e in M1_B3_eigs]}")
print(f"    M₁(B₃) trace:   {int(M1_B3.trace())}")
print(f"    M₁(B₃) det:     {int(M1_B3.det())}")

print(f"\n  DIFFERENCE:")
print(f"    In-plane: B₂={intra_B2}, B₃={intra}  (Δ = {intra - intra_B2})")
print(f"    Between:  B₂={inter_B2}, B₃={inter}  (Δ = {inter - inter_B2})")

if intra > 0 and intra_B2 == 0:
    print(f"\n  *** B₃ HAS IN-PLANE EDGES ({intra}) but B₂ has NONE ({intra_B2})")
    print(f"      The strong force CROSSES the color barrier that EM respects")

print("\nDONE")
