"""
DERIVE the quark backbones FROM the inter-plane structure.
2026-06-25

The open problem: the inter-plane blocks at each q have specific
eigenvalues, singular values, traces, determinants. The quark backbones
are walk-count integers. Does the inter-plane structure PRODUCE them?

Method: at each q, compute the inter-plane restricted walk counts,
resolvent, and spectral data. Check if these give the backbone integers
directly — not by pattern matching, but by spectral projection.
"""

import math
from sage.all import *

m_e = 0.51099895
Bmod = BrandtModule(167)

planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}
plane_names = ['R', 'G', 'B']
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]

plane_of = {}
for pn, verts in planes.items():
    for v in verts:
        plane_of[v] = pn

pdg = {'u': 2.16, 'd': 4.67, 's': 93.4, 'c': 1275.0, 'b': 4180.0, 't': 172570.0}

# ─── The 12×12 core matrix at each q ────────────────────────────────────

print("=" * 80)
print("THE CORE RESTRICTED WALK COUNTS AT EACH q")
print("If the backbone comes from the inter-plane structure, it should")
print("appear in the core-restricted spectral data.")
print("=" * 80)

for q_val in [2, 3, 5, 7, 11, 13]:
    Bq = Bmod.hecke_matrix(q_val)

    # 12×12 core submatrix
    Bq_core = matrix(QQ, 12, 12)
    for i in range(12):
        for j in range(12):
            Bq_core[i, j] = Bq[core[i], core[j]]

    # Core walk counts
    s1_c = int(Bq_core.trace())
    s2_c = int((Bq_core * Bq_core).trace())
    s3_c = int((Bq_core**3).trace())
    s4_c = int((Bq_core**4).trace())
    det_c = int(Bq_core.det())

    # Core eigenvalues
    core_eigs = sorted([RR(e) for e in Bq_core.eigenvalues()], reverse=True)

    # The inter-plane ONLY walk counts (subtract in-plane from core)
    # In-plane submatrices
    inplane_trace_k = {}
    for k in range(1, 5):
        Bq_k = Bq_core**k
        inplane_sum = 0
        for pi, pn in enumerate(plane_names):
            # Indices of this plane within the core ordering
            plane_core_idx = [core.index(v) for v in planes[pn]]
            for ii in plane_core_idx:
                for jj in plane_core_idx:
                    if k == 1 and ii == jj:
                        continue  # don't double-count diagonal for walks
                # Actually for trace, we need diagonal only
            # For trace of restricted power: sum of diagonal elements on this plane
            for idx in plane_core_idx:
                inplane_sum += int(Bq_k[idx, idx])
        inplane_trace_k[k] = inplane_sum

    # Between-plane trace at each k = core trace minus in-plane trace
    # But this isn't quite right — the trace of B^k counts ALL k-walks
    # returning to start, whether they stay in-plane or cross planes.
    # The in-plane contribution at walk k is the trace of (B|_plane)^k,
    # not of B^k restricted to plane diagonal.

    # Let's do it properly: for each plane, compute (B_plane)^k trace
    for k in [1, 2, 3, 4]:
        inplane_k_total = 0
        for pn in plane_names:
            plane_core_idx = [core.index(v) for v in planes[pn]]
            sub = matrix(QQ, 4, 4)
            for i in range(4):
                for j in range(4):
                    sub[i, j] = Bq_core[plane_core_idx[i], plane_core_idx[j]]
            inplane_k_total += int((sub**k).trace())

    print(f"\n  q = {q_val}:")
    print(f"    Core walk counts: σ₁={s1_c}, σ₂={s2_c}, σ₃={s3_c}, σ₄={s4_c}")
    print(f"    Core det = {det_c}")
    print(f"    Core eigenvalues: {[round(float(e), 3) for e in core_eigs]}")

    # The M₁ eigenvalues (coarsened to 3×3)
    M1 = matrix(QQ, 3, 3)
    for i_idx, p1 in enumerate(plane_names):
        for j_idx, p2 in enumerate(plane_names):
            s = 0
            for vi in planes[p1]:
                for vj in planes[p2]:
                    s += Bq[vi, vj]
            M1[i_idx, j_idx] = s

    M1_eigs = sorted([RR(e) for e in M1.eigenvalues()], reverse=True)
    M1_tr = int(M1.trace())
    M1_det = int(M1.det())

    print(f"    M₁ eigenvalues: {[round(float(e), 4) for e in M1_eigs]}")
    print(f"    M₁ trace = {M1_tr}, det = {M1_det}")

    # Now: can we get quark backbones from these quantities?
    # The backbone = m_quark / m_e (the mass ratio)
    # Check: core walk count ratios, M₁ eigenvalue products, etc.

    quantities = {
        'σ₁(core)': s1_c,
        'σ₂(core)': s2_c,
        'σ₃(core)': s3_c,
        'σ₄(core)': s4_c,
        'det(core)': det_c,
        'M₁ trace': M1_tr,
        'M₁ det': M1_det,
        'σ₂/M₁_tr': float(s2_c) / float(M1_tr) if M1_tr != 0 else 0,
        'σ₃/M₁_tr': float(s3_c) / float(M1_tr) if M1_tr != 0 else 0,
        'σ₄/M₁_tr': float(s4_c) / float(M1_tr) if M1_tr != 0 else 0,
        'σ₂·M₁_tr': s2_c * M1_tr,
        'σ₄-σ₂': s4_c - s2_c,
        'σ₄/σ₂': float(s4_c) / float(s2_c) if s2_c != 0 else 0,
        'M₁_det/M₁_tr': float(M1_det) / float(M1_tr) if M1_tr != 0 else 0,
    }

    for qn, qm in pdg.items():
        target = qm / m_e  # the backbone we need
        for qname, qval in quantities.items():
            if qval != 0 and abs(qval) > 0.1:
                dev = abs(float(qval) - target) / target * 100
                if dev < 5:
                    print(f"    *** q={q_val} {qname} = {float(qval):.4f} ≈ {qn} backbone"
                          f" {target:.2f} ({dev:.2f}%)")

# ─── The spectral projection approach ───────────────────────────────────

print("\n" + "=" * 80)
print("SPECTRAL PROJECTION: orbit-a and orbit-b projections of core walks")
print("=" * 80)

B2 = Bmod.hecke_matrix(2)
B2_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        B2_core[i, j] = B2[core[i], core[j]]

# The core has golden eigenvalues. Project the walk counts onto orbit-a and orbit-b.
R_poly = PolynomialRing(QQ, 'T')
T_var = R_poly.gen()
orbit_a = T_var**2 + T_var - 1
core_cp = R_poly(B2_core.charpoly().list())

if core_cp % orbit_a == 0:
    Qb_core = core_cp // orbit_a
    print(f"\n  Core charpoly / (T²+T-1) = Q_b_core(T) of degree {Qb_core.degree()}")
    print(f"  Q_b_core'(1) = {Qb_core.derivative()(1)}")
    print(f"  Q_b_core(0) = {Qb_core(0)}")
    print(f"  Q_b_core(1) = {Qb_core(1)}")
    print(f"  Q_b_core(-1) = {Qb_core(-1)}")

    # The orbit-a projection of each walk count
    # orbit-a eigenvalues: 1/φ and -φ
    # orbit-a contribution to σ_k = (1/φ)^k + (-φ)^k = L_k (Lucas number)
    phi = (1 + sqrt(5)) / 2
    print(f"\n  Orbit-a (Lucas) contribution to core walk counts:")
    for k in range(1, 7):
        lucas_k = (1/phi)**k + (-phi)**k
        core_sigma_k = int((B2_core**k).trace())
        orbit_b_contrib = core_sigma_k - lucas_k
        print(f"    k={k}: σ_k(core) = {core_sigma_k}, L_k = {round(float(lucas_k))}, "
              f"orbit-b = {round(float(orbit_b_contrib))}")

    # The orbit-b walk counts on the core
    print(f"\n  Orbit-b walk counts on core (σ_k - L_k):")
    ob_walks = []
    for k in range(1, 7):
        lucas_k = float((1/phi)**k + (-phi)**k)
        core_sigma_k = int((B2_core**k).trace())
        ob_k = core_sigma_k - round(lucas_k)
        ob_walks.append(ob_k)
        mass_candidate = ob_k * m_e
        match = ""
        for qn, qm in pdg.items():
            dev = abs(mass_candidate - qm) / qm * 100
            if dev < 10 and mass_candidate > 0:
                match = f" ≈ {qn} ({dev:.1f}%)"
        print(f"    k={k}: orbit-b σ_k = {ob_k}, × m_e = {mass_candidate:.2f} MeV{match}")

# ─── The M₁ eigenvalue products across q ────────────────────────────────

print("\n" + "=" * 80)
print("M₁ EIGENVALUE PRODUCTS ACROSS q VALUES")
print("=" * 80)

all_M1_data = {}
for q_val in [2, 3, 5, 7, 11, 13]:
    Bq = Bmod.hecke_matrix(q_val)
    M1 = matrix(QQ, 3, 3)
    for i_idx, p1 in enumerate(plane_names):
        for j_idx, p2 in enumerate(plane_names):
            s = 0
            for vi in planes[p1]:
                for vj in planes[p2]:
                    s += Bq[vi, vj]
            M1[i_idx, j_idx] = s
    all_M1_data[q_val] = {
        'trace': int(M1.trace()),
        'det': int(M1.det()),
        'eigs': sorted([RR(e) for e in M1.eigenvalues()], reverse=True)
    }

# Cross-q products of M₁ traces
print(f"\n  M₁ traces: {[(q, all_M1_data[q]['trace']) for q in [2,3,5,7,11,13]]}")
print(f"\n  Cross-q trace products:")
q_list = [2, 3, 5, 7, 11, 13]
for i in range(len(q_list)):
    for j in range(i, len(q_list)):
        q1, q2 = q_list[i], q_list[j]
        t1, t2 = all_M1_data[q1]['trace'], all_M1_data[q2]['trace']
        prod = t1 * t2
        mass = prod * m_e
        match = ""
        for qn, qm in pdg.items():
            dev = abs(mass - qm) / qm * 100
            if dev < 10:
                match = f" ≈ {qn} ({dev:.1f}%)"
        if match:
            print(f"    Tr(q={q1}) × Tr(q={q2}) = {t1} × {t2} = {prod}"
                  f" × m_e = {mass:.1f} MeV{match}")

# Cross-q trace ratios
print(f"\n  Cross-q trace ratios (as mass backbones):")
for i in range(len(q_list)):
    for j in range(len(q_list)):
        if i == j:
            continue
        q1, q2 = q_list[i], q_list[j]
        t1, t2 = all_M1_data[q1]['trace'], all_M1_data[q2]['trace']
        if t1 != 0:
            ratio = float(t2) / float(t1)
            mass = ratio * m_e
            for qn, qm in pdg.items():
                dev = abs(mass - qm) / qm * 100
                if dev < 10:
                    print(f"    Tr(q={q2})/Tr(q={q1}) = {t2}/{t1} = {ratio:.4f}"
                          f" × m_e = {mass:.3f} MeV ≈ {qn} ({dev:.1f}%)")

# Det ratios
print(f"\n  Cross-q det ratios:")
for i in range(len(q_list)):
    for j in range(len(q_list)):
        if i == j:
            continue
        q1, q2 = q_list[i], q_list[j]
        d1, d2 = all_M1_data[q1]['det'], all_M1_data[q2]['det']
        if d1 != 0:
            ratio = abs(float(d2) / float(d1))
            if ratio > 1:
                mass = ratio * m_e
                for qn, qm in pdg.items():
                    dev = abs(mass - qm) / qm * 100
                    if dev < 10:
                        print(f"    |det(q={q2})/det(q={q1})| = |{d2}/{d1}| = {ratio:.4f}"
                              f" × m_e = {mass:.3f} MeV ≈ {qn} ({dev:.1f}%)")

# ─── The KEY test: does the inter-plane resolvent at q=3 give quark masses?

print("\n" + "=" * 80)
print("INTER-PLANE RESOLVENT AT q=3 (the strong condensate)")
print("The quark propagator should come from B₃ restricted to inter-plane")
print("=" * 80)

B3 = Bmod.hecke_matrix(3)
B3_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        B3_core[i, j] = B3[core[i], core[j]]

# The inter-plane-ONLY matrix at q=3: zero out all in-plane entries
B3_inter = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        vi, vj = core[i], core[j]
        if plane_of[vi] != plane_of[vj]:
            B3_inter[i, j] = B3_core[i, j]

print(f"\n  B₃ inter-plane-only matrix (12×12, in-plane zeroed):")
inter_eigs = sorted([RR(e) for e in B3_inter.eigenvalues()], reverse=True)
print(f"  eigenvalues: {[round(float(e), 4) for e in inter_eigs]}")
print(f"  trace = {int(B3_inter.trace())}")
print(f"  det = {int(B3_inter.det())}")

# Walk counts on the inter-plane-only matrix
for k in range(1, 5):
    sk = int((B3_inter**k).trace())
    mass = sk * m_e
    match = ""
    for qn, qm in pdg.items():
        dev = abs(mass - qm) / qm * 100
        if dev < 10 and mass > 0:
            match = f" ≈ {qn} ({dev:.1f}%)"
    print(f"  σ_{k}(B₃_inter) = {sk}, × m_e = {mass:.2f} MeV{match}")

# Also do B₂ inter-plane-only for comparison
B2_inter = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        vi, vj = core[i], core[j]
        if plane_of[vi] != plane_of[vj]:
            B2_inter[i, j] = B2_core[i, j]

print(f"\n  B₂ inter-plane-only matrix (comparison):")
for k in range(1, 5):
    sk = int((B2_inter**k).trace())
    mass = sk * m_e
    match = ""
    for qn, qm in pdg.items():
        dev = abs(mass - qm) / qm * 100
        if dev < 10 and mass > 0:
            match = f" ≈ {qn} ({dev:.1f}%)"
    print(f"  σ_{k}(B₂_inter) = {sk}, × m_e = {mass:.2f} MeV{match}")

print("\nDONE")
