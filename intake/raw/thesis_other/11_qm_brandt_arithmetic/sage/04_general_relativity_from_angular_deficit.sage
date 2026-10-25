"""
04_general_relativity_from_angular_deficit.sage
Angular deficit φ²−q, Weyl-Ricci decomposition, perturbed tight frame,
lattice Laplacian coefficient, and live Ricci flow surgery on B₂(167).
2026-06-29.
"""

phi = (1 + sqrt(5)) / 2
K = QuadraticField(5, 'a')
a = K.gen()
phi_exact = (1 + a) / 2

M = BrandtModule(167)
B = M.hecke_matrix(2)

# FCC unit vectors
fcc_unit = []
for i in range(3):
    for si in [1, -1]:
        for j in range(i+1, 3):
            for sj in [1, -1]:
                v = [0,0,0]; v[i] = si; v[j] = sj
                fcc_unit.append(vector(QQ, v) / vector(QQ, v).norm())

# ─── §1 Angular deficit φ²−q ─────────────────────────────────────
print("§1 Angular deficit φ²−q at each force")
print(f"  {'q':>3s}  {'φ²−q':>12s}")
for qq in [2, 3, 5, 7]:
    deficit = RR(phi^2 - qq)
    print(f"  {qq:3d}  {deficit:+12.6f}")

# Exact identities in Q(√5)
assert phi_exact^2 - 2 == phi_exact - 1, "FAIL: φ²−2 ≠ 1/φ"
assert phi_exact^2 - 3 == -1/phi_exact^2, "FAIL: φ²−3 ≠ −1/φ²"
print(f"  φ²−2 = 1/φ: PASS")
print(f"  φ²−3 = −1/φ²: PASS")

# ─── §2 Weyl-Ricci decomposition ─────────────────────────────────
print(f"\n§2 Weyl-Ricci decomposition R(q) = Weyl + Ricci")
# Ricci = Norm(a_q), computed from the orbit-a block determinant (not hardcoded)
Vg = (B*B + B - identity_matrix(QQ, 15)).right_kernel().basis_matrix().transpose()
a_q_norms = {q: ZZ(((Vg.transpose()*Vg).inverse() * Vg.transpose() * M.hecke_matrix(q) * Vg).det())
             for q in [2, 3, 5, 7]}
print(f"  {'q':>3s}  {'Weyl':>6s}  {'Ricci':>6s}  {'R(q)':>6s}")
ricci_total = 0
for qq in [2, 3, 5, 7]:
    W = qq^2 - 3*qq + 1
    Ri = a_q_norms[qq]
    R = W + Ri
    ricci_total += Ri
    print(f"  {qq:3d}  {W:+6d}  {Ri:+6d}  {R:+6d}")
print(f"  Σ Ricci = {ricci_total}")
assert ricci_total == 4, f"FAIL: Σ Ricci = {ricci_total}"
R_total = sum(qq^2 - 3*qq + 1 + a_q_norms[qq] for qq in [2,3,5,7])
print(f"  Σ R(q) = {R_total}")
assert R_total == 44

# ─── §3 Local walk counts σ₂(v) ──────────────────────────────────
print(f"\n§3 Local walk counts σ₂(v) = (B²)_vv")
B2 = B * B
local = [int(B2[v,v]) for v in range(15)]
print(f"  {local}")
print(f"  mean = {RR(sum(local))/15:.4f}")
print(f"  distinct values: {sorted(set(local))}")

# ─── §4 Tight-frame along [111] ──────────────────────────────────
print(f"\n§4 Tight-frame projection along [111]")
r_hat = vector(RR, [1,1,1]) / sqrt(RR(3))
proj_sum = sum(RR(r_hat.dot_product(vector(RR, ni)))^2 for ni in fcc_unit)
print(f"  Σ (r̂·n̂)² = {proj_sum:.6f}")
assert abs(proj_sum - 4) < 1e-10, "FAIL"
print(f"  = σ₁ = 4: PASS")

# Laplacian coefficient
coeff = RR(4) / (2 * 12)
print(f"  σ₁/(2Z_A) = {coeff:.6f} = 1/(2d) = {RR(1)/6:.6f}: {'PASS' if abs(coeff - 1/6) < 1e-10 else 'FAIL'}")

# ─── §5 Ricci flow with REAL Ollivier-Ricci curvatures ────────────
print(f"\n§5 Ricci flow surgery on B₂(167)")
print(f"  Using actual Wasserstein-1 Ollivier-Ricci curvatures")

from scipy.optimize import linprog
import numpy as np

shed = {0, 11, 12}
core = set(range(15)) - shed

edges = [(i,j) for i in range(15) for j in range(i+1,15) if B[i,j]>0 or B[j,i]>0]
bridges = [(u,v) for (u,v) in edges if (u in shed) != (v in shed)]
core_edges = [(u,v) for (u,v) in edges if u in core and v in core]

print(f"  edges: {len(edges)}, bridges: {len(bridges)}, core: {len(core_edges)}")

# Core submatrix properties
core_list = sorted(core)
B_core = Matrix(ZZ, [[B[i,j] for j in core_list] for i in core_list])
det_core = B_core.det()
shed_trace = sum(int(B[v,v]) for v in shed)
core_trace = sum(int(B[v,v]) for v in core)
print(f"  det(core) = {det_core}")
assert det_core == 21
print(f"  shed trace = {shed_trace}, core trace = {core_trace}")

x = polygen(ZZ)
orbit_a = x^2 + x - 1
_, remainder = B_core.charpoly().quo_rem(orbit_a)
print(f"  T²+T−1 | core charpoly: remainder = {remainder}")
assert remainder == 0

# Compute REAL Ollivier-Ricci curvature via Wasserstein-1 LP
def bfs_dist(adj, n, src):
    dist = [-1]*n; dist[src]=0; q=[src]; h=0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(n):
            if adj[u,v] > 0 and dist[v] == -1:
                dist[v] = dist[u] + 1; q.append(v)
    return dist

dm = [bfs_dist(B, 15, s) for s in range(15)]

def w1(mu, nu):
    N = 15*15
    c = np.array([float(dm[i][j]) for i in range(15) for j in range(15)])
    A_eq = np.zeros((30, N)); b_eq = np.zeros(30)
    for i in range(15):
        for j in range(15):
            A_eq[i, i*15+j] = 1.0
            A_eq[15+j, i*15+j] = 1.0
        b_eq[i] = float(mu[i]); b_eq[15+i] = float(nu[i])
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=[(0,None)]*N, method='highs')
    return res.fun

kappas = {}
for (u, v) in edges:
    mu_u = np.array([float(B[u,w])/3 for w in range(15)])
    mu_v = np.array([float(B[v,w])/3 for w in range(15)])
    kappas[(u,v)] = 1.0 - w1(mu_u, mu_v)

print(f"\n  Ollivier-Ricci curvatures (Wasserstein-1):")
for e in edges:
    loc = "BRIDGE" if (e[0] in shed) != (e[1] in shed) else "core"
    print(f"    {e}: κ = {kappas[e]:+.4f}  {loc}")

# Run normalised Ricci flow: dw/dt = -κ·w (correct sign)
weights = {e: RR(1.0) for e in edges}
dt = RR(0.005)
n_steps = 4000

for step in range(n_steps):
    dw = {e: -kappas[e] * float(weights[e]) * float(dt) for e in edges}
    for e in edges:
        weights[e] = RR(max(0, float(weights[e]) + dw[e]))
    total = sum(float(weights[e]) for e in edges)
    if total > 0:
        for e in edges: weights[e] = RR(float(weights[e]) * 19.0 / total)

bridge_w = sum(float(weights[e]) for e in bridges)
core_w = sum(float(weights[e]) for e in core_edges)
print(f"\n  After {n_steps} flow steps (dt={float(dt)}):")
print(f"  bridge weight: {bridge_w:.6f} ({100*bridge_w/19:.1f}%)")
print(f"  core weight:   {core_w:.6f} ({100*core_w/19:.1f}%)")
for e in bridges:
    collapsed = "COLLAPSED" if float(weights[e]) < 0.01 else ""
    print(f"    bridge {e}: w = {float(weights[e]):.8f}  {collapsed}")

print(f"\nDone.")
