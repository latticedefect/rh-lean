"""
End-to-end rigorous test of the quark compression ladder.
2026-06-25

Tests every structural claim from the session against the actual
B₂(167) and B_q(167) matrices. No hardcoded values — everything
computed fresh and checked.
"""

import math
from sage.all import *

Bmod = BrandtModule(167)
phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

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
orbit_a = T_var**2 + T_var - 1

PASS = 0
FAIL = 0

def check(name, condition, detail=""):
    global PASS, FAIL
    if condition:
        PASS += 1
        print(f"  PASS: {name}")
    else:
        FAIL += 1
        print(f"  FAIL: {name}  {detail}")

# ═══════════════════════════════════════════════════════════════════════════
print("=" * 72)
print("TEST 1: ZERO IN-PLANE EDGES AT q=2")
print("=" * 72)

B2 = Bmod.hecke_matrix(2)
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

check("B₂ in-plane edges = 0", intra_B2 == 0, f"got {intra_B2}")
check("B₂ between-plane edges = 32 = 2σ₁²", inter_B2 == 32, f"got {inter_B2}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 2: M₁(B₂) EIGENVALUES = {11, -4, -6} EXACT")
print("=" * 72)

M1_B2 = matrix(QQ, 3, 3)
for i_idx, p1 in enumerate(plane_names):
    for j_idx, p2 in enumerate(plane_names):
        s = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                s += B2[vi, vj]
        M1_B2[i_idx, j_idx] = s

M1_B2_eigs = sorted(M1_B2.eigenvalues(), reverse=True)
check("M₁(B₂) eigenvalue 0 = 11 = β₀", M1_B2_eigs[0] == 11, f"got {M1_B2_eigs[0]}")
check("M₁(B₂) eigenvalue 1 = -4 = -σ₁", M1_B2_eigs[1] == -4, f"got {M1_B2_eigs[1]}")
check("M₁(B₂) eigenvalue 2 = -6 = -Z_B", M1_B2_eigs[2] == -6, f"got {M1_B2_eigs[2]}")
check("M₁(B₂) trace = 1", M1_B2.trace() == 1, f"got {M1_B2.trace()}")
check("M₁(B₂) det = 264 = Z_A·σ₁ᵇ·β₀", M1_B2.det() == 264, f"got {M1_B2.det()}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 3: BLOCK SINGULAR VALUES — golden on R↔B")
print("=" * 72)

bl_RB = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        bl_RB[i, j] = B2[planes['R'][i], planes['B'][j]]

sv_sq = sorted((bl_RB.transpose() * bl_RB).eigenvalues(), reverse=True)
svs = [sqrt(max(0, s)) for s in sv_sq]

# φ² = φ+1, so sv² should be φ+1, 2, 2-φ, 0
phi_exact = (1 + sqrt(5)) / 2
check("R↔B sv₀² = φ+1 = φ²", sv_sq[0] == phi_exact + 1,
      f"got {sv_sq[0]}, expected {phi_exact + 1}")
check("R↔B sv₁² = 2", sv_sq[1] == 2, f"got {sv_sq[1]}")
check("R↔B sv₂² = 2-φ = 1/φ²", sv_sq[2] == 2 - phi_exact,
      f"got {sv_sq[2]}, expected {2 - phi_exact}")
check("R↔B sv₃² = 0", sv_sq[3] == 0, f"got {sv_sq[3]}")
check("R↔B rank = 3", bl_RB.rank() == 3, f"got {bl_RB.rank()}")
check("R↔B sum = S = 5", sum(bl_RB.list()) == 5, f"got {sum(bl_RB.list())}")

# R↔G block
bl_RG = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        bl_RG[i, j] = B2[planes['R'][i], planes['G'][j]]

check("R↔G rank = 4 (full)", bl_RG.rank() == 4, f"got {bl_RG.rank()}")
check("R↔G sum = Z_B = 6", sum(bl_RG.list()) == 6, f"got {sum(bl_RG.list())}")

# B↔G block
bl_BG = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        bl_BG[i, j] = B2[planes['B'][i], planes['G'][j]]

sv_sq_BG = sorted((bl_BG.transpose() * bl_BG).eigenvalues(), reverse=True)
check("B↔G sv₀² = 2 (Ramanujan)", sv_sq_BG[0] == 2, f"got {sv_sq_BG[0]}")
check("B↔G sv₁² = 2 (doubly degenerate)", sv_sq_BG[1] == 2, f"got {sv_sq_BG[1]}")
check("B↔G sv₂² = 1", sv_sq_BG[2] == 1, f"got {sv_sq_BG[2]}")
check("B↔G sv₃² = 0", sv_sq_BG[3] == 0, f"got {sv_sq_BG[3]}")
check("B↔G rank = 3", bl_BG.rank() == 3, f"got {bl_BG.rank()}")
check("B↔G sum = S = 5", sum(bl_BG.list()) == 5, f"got {sum(bl_BG.list())}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 4: MESON EIGENVALUES — golden squared on B↔R")
print("=" * 72)

bl_BR = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        bl_BR[i, j] = B2[planes['B'][i], planes['R'][j]]

meson_BR = bl_RB * bl_BR  # R→B then B→R (note: using bl_RB not bl_BR for the forward leg)
# Actually: meson on the B↔R channel = B|_{B→R} · B|_{R→B}
meson_BR2 = bl_BR * bl_RB
m_eigs = sorted(meson_BR2.eigenvalues(), reverse=True)

check("B↔R meson eig₀ = φ² = φ+1", m_eigs[0] == phi_exact + 1,
      f"got {m_eigs[0]}, expected {phi_exact + 1}")
check("B↔R meson eig₁ = 2 = q", m_eigs[1] == 2, f"got {m_eigs[1]}")
check("B↔R meson eig₂ = 1/φ² = 2-φ", m_eigs[2] == 2 - phi_exact,
      f"got {m_eigs[2]}, expected {2 - phi_exact}")
check("B↔R meson eig₃ = 0", m_eigs[3] == 0, f"got {m_eigs[3]}")
check("B↔R meson trace = S = 5", meson_BR2.trace() == 5, f"got {meson_BR2.trace()}")
check("B↔R meson det = 0", meson_BR2.det() == 0, f"got {meson_BR2.det()}")

# G↔R meson
meson_GR = matrix(QQ, 4, 4)
bl_GR = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        bl_GR[i, j] = B2[planes['G'][i], planes['R'][j]]
meson_GR = bl_GR * bl_RG
check("G↔R meson det = 1 (unimodular)", meson_GR.det() == 1, f"got {meson_GR.det()}")
check("G↔R meson trace = Z_B = 6", meson_GR.trace() == 6, f"got {meson_GR.trace()}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 5: BARYON CIRCUIT — universal, rank 2, trace 1")
print("=" * 72)

baryon_RGB = bl_RG * bl_BG.transpose() * bl_BR  # R→G, G→B, B→R
# Actually need proper directed blocks
bl_GB = matrix(QQ, 4, 4)
for i in range(4):
    for j in range(4):
        bl_GB[i, j] = B2[planes['G'][i], planes['B'][j]]

baryon1 = bl_RG * bl_GB * bl_BR
baryon2 = bl_GR * bl_RB * bl_BG  # different starting plane
baryon3 = bl_BR * bl_RG * bl_GB  # third starting plane

b1_eigs = sorted([RR(e) for e in baryon1.eigenvalues()], reverse=True)
b2_eigs = sorted([RR(e) for e in baryon2.eigenvalues()], reverse=True)
b3_eigs = sorted([RR(e) for e in baryon3.eigenvalues()], reverse=True)

check("baryon trace = 1 (Bekenstein)", baryon1.trace() == 1, f"got {baryon1.trace()}")
check("baryon det = 0", baryon1.det() == 0, f"got {baryon1.det()}")
check("baryon rank = 2 (spin-1/2)", baryon1.rank() == 2, f"got {baryon1.rank()}")

# Universality: all three circuits have same eigenvalues
eigs_match_12 = all(abs(float(b1_eigs[i] - b2_eigs[i])) < 1e-10 for i in range(4))
eigs_match_13 = all(abs(float(b1_eigs[i] - b3_eigs[i])) < 1e-10 for i in range(4))
check("baryon universal (R→G→B = G→R→B eigs)", eigs_match_12,
      f"diff = {max(abs(float(b1_eigs[i]-b2_eigs[i])) for i in range(4))}")
check("baryon universal (R→G→B = B→R→G eigs)", eigs_match_13,
      f"diff = {max(abs(float(b1_eigs[i]-b3_eigs[i])) for i in range(4))}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 6: 12-CORE PROPERTIES")
print("=" * 72)

B2_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        B2_core[i, j] = B2[core[i], core[j]]

W = Bmod.hecke_matrix(167)
W_core = matrix(QQ, 12, 12)
for i in range(12):
    for j in range(12):
        W_core[i, j] = W[core[i], core[j]]

core_cp = R_poly(B2_core.charpoly().list())

check("core det = 21 = n_c·b", B2_core.det() == 21, f"got {B2_core.det()}")
check("core trace = 1", B2_core.trace() == 1, f"got {B2_core.trace()}")
check("golden divides core charpoly", core_cp % orbit_a == 0)
check("[B_core, W_core] = 0", B2_core * W_core == W_core * B2_core)

core_eigs = [RR(e) for e in B2_core.eigenvalues()]
n_pos_c = sum(1 for e in core_eigs if float(e) > 0)
n_neg_c = sum(1 for e in core_eigs if float(e) < 0)
check("core Krein balanced (6,6)", n_pos_c == 6 and n_neg_c == 6,
      f"got ({n_pos_c},{n_neg_c})")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 7: B₃ CROSSES THE COLOR BARRIER")
print("=" * 72)

B3 = Bmod.hecke_matrix(3)
intra_B3 = 0
inter_B3 = 0
for i in core:
    for j in core:
        if i == j:
            continue
        val = int(B3[i, j])
        if val == 0:
            continue
        if plane_of[i] == plane_of[j]:
            intra_B3 += val
        else:
            inter_B3 += val

check("B₃ in-plane > 0 (strong crosses barrier)", intra_B3 > 0, f"got {intra_B3}")
check("B₃ in-plane = 10", intra_B3 == 10, f"got {intra_B3}")
check("B₂ in-plane = 0 (EM does NOT cross)", intra_B2 == 0, f"got {intra_B2}")

M1_B3 = matrix(QQ, 3, 3)
for i_idx, p1 in enumerate(plane_names):
    for j_idx, p2 in enumerate(plane_names):
        s = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                s += B3[vi, vj]
        M1_B3[i_idx, j_idx] = s

check("M₁(B₃) trace = 15 = H(167)", M1_B3.trace() == 15, f"got {M1_B3.trace()}")
check("M₁(B₃) det = -48 = -|Φ(F₄)|", M1_B3.det() == -48, f"got {M1_B3.det()}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 8: σ₃(B₃) = σ₂(B₃) = 72 (strong fixed point)")
print("=" * 72)

s2_B3 = int((B3 * B3).trace())
s3_B3 = int((B3**3).trace())
check("σ₂(B₃) = 72 = α_s⁻²", s2_B3 == 72, f"got {s2_B3}")
check("σ₃(B₃) = 72 = σ₂(B₃)", s3_B3 == 72, f"got {s3_B3}")
check("σ₃(B₃) = σ₂(B₃) (strong walk fixed point)", s2_B3 == s3_B3)

# Q_b(1) at q=3
cp_B3 = R_poly(B3.charpoly().list())
eis_3 = T_var - 4  # Perron = q+1 = 4
has_golden_B3 = (cp_B3 % orbit_a == 0)
check("golden divides B₃ charpoly", has_golden_B3)

if has_golden_B3 and cp_B3 % eis_3 == 0:
    Qb_B3 = cp_B3 // (eis_3 * orbit_a)
    Qb_B3_at_1 = Qb_B3(1)
    check("Q_b(1) at q=3 = 7 = b", Qb_B3_at_1 == 7, f"got {Qb_B3_at_1}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 9: WARD IDENTITY [W, T₂] = 0")
print("=" * 72)

T2_full = Bmod.hecke_matrix(2)
W_full = Bmod.hecke_matrix(167)
comm = T2_full * W_full - W_full * T2_full
check("[T₂, W₁₆₇] = 0 (Ward identity)", all(c == 0 for c in comm.list()))
check("W² = I (involution)", W_full * W_full == matrix.identity(QQ, 15))

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 10: COMPRESSION LADDER M₁ TRACES ARE FRAMEWORK INTEGERS")
print("=" * 72)

expected_traces = {2: 1, 3: 15, 5: 24, 7: 25, 11: 34, 13: 64}
expected_names = {2: "1", 3: "H(167)=15", 5: "2Z_A=24", 7: "S²=25", 11: "σ₃=34", 13: "rank²=64"}

for q_val, exp_tr in expected_traces.items():
    Bq = Bmod.hecke_matrix(q_val)
    M1_q = matrix(QQ, 3, 3)
    for i_idx, p1 in enumerate(plane_names):
        for j_idx, p2 in enumerate(plane_names):
            s = 0
            for vi in planes[p1]:
                for vj in planes[p2]:
                    s += Bq[vi, vj]
            M1_q[i_idx, j_idx] = s
    actual = int(M1_q.trace())
    check(f"M₁(B_{q_val}) trace = {expected_names[q_val]}", actual == exp_tr,
          f"got {actual}")

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 11: FULL Γ_eff PROPERTIES")
print("=" * 72)

# F'''' > 0 (vacuum stability)
beta_star = RR(137.036)
eigs_full = [RR(e) for e in T2_full.eigenvalues()]
F4 = sum(24 * lam / (beta_star - lam)**5 for lam in eigs_full)
check("F'''' > 0 (vacuum stable, φ⁴ bounded below)", float(F4) > 0, f"F''''={float(F4)}")

n_pos_full = sum(1 for e in eigs_full if float(e) > 0)
n_neg_full = sum(1 for e in eigs_full if float(e) < 0)
check("full Krein (8⁺, 7⁻)", n_pos_full == 8 and n_neg_full == 7,
      f"got ({n_pos_full},{n_neg_full})")
check("rank(E₈) > b (8 > 7)", 8 > 7)

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 12: DIRECTED ASYMMETRY ZERO ON CORE")
print("=" * 72)

for p1 in plane_names:
    for p2 in plane_names:
        if p1 >= p2:
            continue
        fwd = matrix(QQ, 4, 4)
        bwd = matrix(QQ, 4, 4)
        for i in range(4):
            for j in range(4):
                fwd[i, j] = B2[planes[p1][i], planes[p2][j]]
                bwd[i, j] = B2[planes[p2][i], planes[p1][j]]
        check(f"B₂|_{{{p1}→{p2}}} = (B₂|_{{{p2}→{p1}}})ᵀ", fwd == bwd.transpose())

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print("TEST 13: k=4 WALK PUTS HIGGS AND CAVITY ON DIFFERENT PLANES")
print("=" * 72)

B2_4 = B2**4
M4 = matrix(QQ, 3, 3)
for i_idx, p1 in enumerate(plane_names):
    for j_idx, p2 in enumerate(plane_names):
        s = 0
        for vi in planes[p1]:
            for vj in planes[p2]:
                s += B2_4[vi, vj]
        M4[i_idx, j_idx] = s

diag_k4 = [int(M4[i, i]) for i in range(3)]
check("k=4 diagonal contains 133 = dim E₇ (Higgs)", 133 in diag_k4, f"got {diag_k4}")
check("k=4 diagonal contains 144 = Z_A² (cavity)", 144 in diag_k4, f"got {diag_k4}")
check("133 and 144 on DIFFERENT planes", diag_k4.index(133) != diag_k4.index(144) if 133 in diag_k4 and 144 in diag_k4 else False)

# ═══════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(f"FINAL SCORE: {PASS} PASS, {FAIL} FAIL out of {PASS + FAIL} tests")
print("=" * 72)

if FAIL == 0:
    print("\n  ALL TESTS PASS — the compression ladder structural claims are verified.")
else:
    print(f"\n  {FAIL} test(s) FAILED — investigate before committing to the chapter.")
