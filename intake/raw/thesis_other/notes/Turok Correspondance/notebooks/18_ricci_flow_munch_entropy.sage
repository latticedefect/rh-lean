# 18_ricci_flow_munch_entropy.sage  (2026-09-03)
# Reproduces, on B_2(p), the Ollivier-Ricci / Munch W-entropy / surgery claims
# standing on thesis receipts (thesis_final/experiments/sage/ch04_substrate/):
#   236_ollivier_ricci_charge_quantum.sage  -- kappa in {-2/3,-1/3,0,+1/3} on 19
#     undirected edges of B_2(167), multiplicities (5,4,6,4)
#   236g_munch_W_entropy.sage  -- Munch W(t) = t*I(t) + N(t) on u(t)=exp(-tL)delta_v,
#     monotone non-increasing from all 15 starting vertices, t=0.1..10.0 step 0.1
#   236i_surgery_decomposition.sage -- normalised Ricci flow surgery at p=167:
#     4 edges collapse, core {1..10,13,14} (12 vtx) + shed {0,11,12} (3 vtx),
#     core det = +21, core charpoly divisible by T^2+T-1
#   236j_gravity_from_flow.sage -- surgery core/shed sizes across the cascade
#     p = 23,67,107,167,197,263,349 : 2/1, 6/0, 10/0, 12/3, 15/2, 21/2, 27/2
#   238d_W_entropy_cascade.sage -- W monotone at 18 primes (cascade+particle+
#     control, dim <= 25 filter): 23,67,107,167,197,263,37,43,53,61,73,83,97,
#     109,127,139,157,181 (349 filtered out, dim=29>25)
#   240c_ym_gap_ratio_color_factor.sage -- normalised-Laplacian spectral gap,
#     full graph vs post-surgery core, at q=2,3,5,7 on B_q(167): gap ratios
#     1.8382 (q=2, EM), 1.1957 (q=3, strong), 1.0028 (q=5, weak), 1.0 (q=7, gravity)
# Numbers only.
from sage.all import *
import numpy as np

# =============================================================================
# Shared helpers
# =============================================================================

def build_graph(B):
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    return G

def ollivier_curvature_lp(W_mat, i, j, dist_cache):
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0:
        return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn))
    deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15:
        return 0.0
    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b] * dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        p.solve()
        return 1.0 - p.get_objective_value() / d_ij
    except Exception:
        return 0.0

def eig_heat_kernel_setup(B, row_sum=3.0):
    """Eigendecompose L = I - B/row_sum once; returns (evals, V, Vinv) for
    fast evaluation of u(t) = exp(-tL) delta_v0 = V @ (exp(-t*evals)*Vinv[:,v0])."""
    nn = B.nrows()
    Bn = np.array(B, dtype=float)
    L = np.eye(nn) - Bn / row_sum
    evals, V = np.linalg.eig(L)
    Vinv = np.linalg.inv(V)
    return evals, V, Vinv

def heat_kernel_fast(v0, t, evals, V, Vinv):
    coeffs = np.exp(-t*evals) * Vinv[:, v0]
    return np.real(V @ coeffs)

def nash_entropy_fast(u):
    mask = u > 1e-30
    return float(np.sum(u[mask] * np.log(u[mask])))

def fisher_information_fast(u, P):
    nn = len(u)
    total = 0.0
    for v in range(nn):
        if u[v] < 1e-30:
            continue
        log_uv = np.log(u[v])
        gamma1 = 0.0
        for w in range(nn):
            if P[v,w] > 1e-15 and u[w] > 1e-30:
                gamma1 += P[v,w] * (np.log(u[w]) - log_uv)**2
        gamma1 /= 2.0
        total += u[v] * gamma1
    return total

def W_entropy_fast(u, P, t):
    N = nash_entropy_fast(u)
    I = fisher_information_fast(u, P)
    return t*I + N, N, I


# =============================================================================
# (a) Ollivier-Ricci curvature multiplicities at p = 167
#     stands on: 236_ollivier_ricci_charge_quantum.sage
# =============================================================================
print("=" * 78)
print("(a) OLLIVIER-RICCI CURVATURE STRATA ON B_2(167)")
print("=" * 78)

p167 = 167
B167 = BrandtModule(p167).hecke_matrix(2)
n167 = B167.nrows()
G167 = build_graph(B167)
dist167 = {}
for i in range(n167):
    for j in range(n167):
        dist167[(i,j)] = G167.distance(i,j) if i != j else 0
edges167 = [(i,j) for i in range(n167) for j in range(i+1, n167)
            if B167[i,j] > 0 or B167[j,i] > 0]

curv_exact = []
max_dev = 0.0
for (i,j) in edges167:
    k = ollivier_curvature_lp(Matrix(RDF, B167), i, j, dist167)
    nearest = round(k*3)/3.0
    max_dev = max(max_dev, abs(k - nearest))
    curv_exact.append(QQ(round(k*3))/QQ(3))

from collections import Counter
mult = Counter(curv_exact)
print(f"  edges = {len(edges167)}")
print(f"  max deviation from k/3 = {max_dev:.2e}")
print(f"  {'value':>8} {'mult':>5}")
for v in [QQ(-2)/3, QQ(-1)/3, QQ(0), QQ(1)/3, QQ(2)/3]:
    print(f"  {str(v):>8} {mult.get(v,0):>5}")
found = tuple(mult.get(v,0) for v in [QQ(-2)/3, QQ(-1)/3, QQ(0), QQ(1)/3])
expected = (5,4,6,4)
print(f"  found (k=-2,-1,0,+1) multiplicities = {found}")
print(f"  expected (from 236) = {expected}")
print("  matches" if found == expected else f"  differs: found {found} vs expected {expected}")


# =============================================================================
# (b) Munch W-entropy monotonicity from all 15 starting vertices at p = 167
#     stands on: 236g_munch_W_entropy.sage
# =============================================================================
print()
print("=" * 78)
print("(b) MUNCH W-ENTROPY MONOTONICITY ON B_2(167), ALL 15 STARTING VERTICES")
print("=" * 78)

evals167, V167, Vinv167 = eig_heat_kernel_setup(B167, row_sum=3.0)
P167 = np.array(B167, dtype=float) / 3.0
t_values_b = [k/10.0 for k in range(1, 101)]   # 0.1 .. 10.0, matches 236g

print(f"  {'v0':>3} {'monotone':>10} {'max_dW':>14} {'W(t_min)':>10} {'W(t_max)':>10}")
overall_max_pos = -1e18
per_vertex = []
for v0 in range(n167):
    W_traj = []
    for t in t_values_b:
        u = heat_kernel_fast(v0, t, evals167, V167, Vinv167)
        Wv, _, _ = W_entropy_fast(u, P167, t)
        W_traj.append(Wv)
    diffs = [W_traj[i+1]-W_traj[i] for i in range(len(W_traj)-1)]
    max_dW = max(diffs)
    overall_max_pos = max(overall_max_pos, max_dW)
    is_mono = all(d <= 1e-8 for d in diffs)
    per_vertex.append((v0, is_mono, max_dW, W_traj[0], W_traj[-1]))
    print(f"  {v0:>3} {str(is_mono):>10} {max_dW:>14.3e} {W_traj[0]:>10.5f} {W_traj[-1]:>10.5f}")

n_mono = sum(1 for r in per_vertex if r[1])
print(f"  monotone-decreasing from {n_mono}/{n167} starting vertices")
print(f"  global max positive increment of W over the grid = {overall_max_pos:.3e}")
print("  expected: <= 0 up to rounding (tolerance 1e-8)")
print("  matches" if overall_max_pos <= 1e-8 else f"  differs: max increment {overall_max_pos:.3e} exceeds tolerance")

# detailed trajectory from v0 = 0, matching 236g section 2 spot values
print()
print("  detailed trajectory from v0 = 0 (spot t-values):")
print(f"  {'t':>6} {'W(t)':>12} {'N(t)':>12} {'I(t)':>12}")
for t in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0]:
    u = heat_kernel_fast(0, t, evals167, V167, Vinv167)
    Wv, Nv, Iv = W_entropy_fast(u, P167, t)
    print(f"  {t:>6.1f} {Wv:>12.6f} {Nv:>12.6f} {Iv:>12.6f}")
print("  expected (236g, v0=0): t=0.1 W=0.2124; t=0.5 W=0.0424; t=1.0 W=-0.2320;")
print("  t=2.0 W=-0.6304; t=5.0 W=-1.2888; t=10.0 W=-1.6871")


# =============================================================================
# (c),(d) Normalised Ricci flow surgery: dead edges, core, shed, core det,
#         T^2+T-1 divisibility at p=167; core/shed sizes across the cascade
#         stands on: 236i_surgery_decomposition.sage, 236j_gravity_from_flow.sage
# =============================================================================
def ricci_surgery(p_val, dt=0.05, max_steps=1500, recompute_every=50):
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()
    G = build_graph(B)
    if not G.is_connected():
        return None
    edges_list = list(G.edges(labels=False))
    dist_cache = {}
    for i in range(nn):
        for j in range(nn):
            dist_cache[(i,j)] = G.distance(i,j) if i != j else 0
    W = Matrix(RDF, B)
    kappas = {}
    for (i,j) in edges_list:
        kappas[(i,j)] = ollivier_curvature_lp(W, i, j, dist_cache)
    for step in range(1, max_steps + 1):
        total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            factor = max(1e-10, 1.0 - dt * kap)
            W[ii,jj] *= factor
            W[jj,ii] *= factor
        total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(nn):
                for jj in range(nn):
                    W[ii,jj] *= s
        if step % recompute_every == 0:
            new_kappas = {}
            for (i,j) in edges_list:
                if W[i,j] > 1e-15:
                    new_kappas[(i,j)] = ollivier_curvature_lp(W, i, j, dist_cache)
            kappas = new_kappas
    max_w = max(W[i,j] for (i,j) in edges_list)
    threshold = max_w * 1e-6
    dead = [(i,j) for (i,j) in edges_list if W[i,j] < threshold]
    alive = [(i,j) for (i,j) in edges_list if W[i,j] >= threshold]
    G_cut = Graph(nn)
    for (i,j) in alive:
        G_cut.add_edge(i, j)
    components = G_cut.connected_components()
    components.sort(key=lambda c: -len(c))
    core = sorted(components[0])
    shed = sorted([v for c in components[1:] for v in c])
    B_core = Matrix(ZZ, len(core), len(core))
    for i_idx, i in enumerate(core):
        for j_idx, j in enumerate(core):
            B_core[i_idx, j_idx] = B[i, j]
    core_det = B_core.det()
    x = polygen(QQ, 'x')
    core_cp = B_core.charpoly(x)
    golden_factor = x^2 + x - 1
    divides = (core_cp % golden_factor) == 0
    return {'p': p_val, 'dim': nn, 'dead': dead, 'core': core, 'shed': shed,
            'core_det': core_det, 'core_cp': core_cp, 'divides': divides}

print()
print("=" * 78)
print("(c) SURGERY AT p = 167")
print("=" * 78)

r167 = ricci_surgery(167)
print(f"  dead edges (4 collapse) = {r167['dead']}")
print(f"  core = {r167['core']}  (size {len(r167['core'])})")
print(f"  shed = {r167['shed']}  (size {len(r167['shed'])})")
print(f"  core det = {r167['core_det']}")
print(f"  core charpoly = {r167['core_cp']}")
print(f"  T^2+T-1 divides core charpoly: {r167['divides']}")
exp_dead = [(0,1),(2,11),(7,8),(9,12)]
exp_core = [1,2,3,4,5,6,7,8,9,10,13,14]
exp_shed = [0,11,12]
ok_dead = sorted(r167['dead']) == sorted(exp_dead)
ok_core = r167['core'] == exp_core
ok_shed = r167['shed'] == exp_shed
ok_det = r167['core_det'] == 21
print(f"  dead edges: {'matches' if ok_dead else 'differs: ' + str(r167['dead'])}")
print(f"  core: {'matches' if ok_core else 'differs: ' + str(r167['core'])}")
print(f"  shed: {'matches' if ok_shed else 'differs: ' + str(r167['shed'])}")
print(f"  core det = +21: {'matches' if ok_det else 'differs: ' + str(r167['core_det'])}")
print(f"  T^2+T-1 | core charpoly: {'matches' if r167['divides'] else 'differs: does not divide'}")

print()
print("=" * 78)
print("(d) CORE/SHED SIZES ACROSS THE CASCADE p = 23,67,107,167,197,263,349")
print("=" * 78)

cascade_primes_d = [23, 67, 107, 167, 197, 263, 349]
role_map = {23:'seed', 67:'space', 107:'e-rung', 167:'VACUUM',
            197:'electron', 263:'muon', 349:'tau'}
expected_cs = {23:(2,1), 67:(6,0), 107:(10,0), 167:(12,3), 197:(15,2), 263:(21,2), 349:(27,2)}

surgery_results = {167: r167}
print(f"  {'p':>4} {'role':>9} {'dim':>4} {'core':>5} {'shed':>5} {'core det':>9} {'expected core/shed':>18}")
for p_val in cascade_primes_d:
    if p_val == 167:
        r = r167
    else:
        r = ricci_surgery(p_val)
        surgery_results[p_val] = r
    c, s = len(r['core']), len(r['shed'])
    exp_c, exp_s = expected_cs[p_val]
    tag = 'matches' if (c, s) == (exp_c, exp_s) else f'differs: got {c}/{s}'
    print(f"  {p_val:>4} {role_map[p_val]:>9} {r['dim']:>4} {c:>5} {s:>5} {int(r['core_det']):>9} "
          f"{str(exp_c)+'/'+str(exp_s):>18}  {tag}")


# =============================================================================
# (e) W-entropy monotonicity across 18 primes (cascade + particle + control,
#     dim <= 25 filter)  -- stands on: 238d_W_entropy_cascade.sage
# =============================================================================
print()
print("=" * 78)
print("(e) W-ENTROPY MONOTONICITY ACROSS THE 238d PRIME LIST (dim <= 25)")
print("=" * 78)

cascade_primes_e = [23, 67, 107, 167]
particle_primes_e = [197, 263, 349]
control_primes_e = [37, 43, 53, 61, 73, 83, 97, 109, 127, 139, 157, 181]
all_primes_e = cascade_primes_e + particle_primes_e + control_primes_e

t_values_e = [k/10.0 for k in range(1, 51)]   # 0.1 .. 5.0, matches 238d

test_primes = []
for p_val in all_primes_e:
    dim = BrandtModule(p_val).dimension()
    if dim <= 25:
        test_primes.append((p_val, dim))

print(f"  candidates = {len(all_primes_e)}, passing dim<=25 filter = {len(test_primes)}")
print(f"  {'p':>5} {'dim':>4} {'monotone':>10} {'n_tested':>8} {'lambda1':>9} {'W_first':>10} {'W_last':>10}")

n_pass = 0
for p_val, dim in test_primes:
    B_mat = BrandtModule(p_val).hecke_matrix(2)
    nn = B_mat.nrows()
    evals, V, Vinv = eig_heat_kernel_setup(B_mat, row_sum=3.0)
    P_mat = np.array(B_mat, dtype=float) / 3.0
    L_eigs = sorted([float(e.real()) for e in
                      (identity_matrix(RDF, nn) - Matrix(RDF, B_mat)/3.0).eigenvalues()])
    lambda1 = L_eigs[1] if len(L_eigs) > 1 else 0

    all_mono = True
    n_tested = 0
    first_W = None
    last_W = None
    for v0 in range(min(nn, 5)):
        W_traj = []
        for t in t_values_e:
            u = heat_kernel_fast(v0, t, evals, V, Vinv)
            Wv, _, _ = W_entropy_fast(u, P_mat, t)
            W_traj.append(Wv)
        diffs = [W_traj[i+1]-W_traj[i] for i in range(len(W_traj)-1)]
        mono = all(d <= 1e-10 for d in diffs)
        n_tested += 1
        if not mono:
            all_mono = False
        if v0 == 0:
            first_W, last_W = W_traj[0], W_traj[-1]
    if all_mono:
        n_pass += 1
    print(f"  {p_val:>5} {dim:>4} {str(all_mono):>10} {n_tested:>8} {lambda1:>9.5f} "
          f"{first_W:>10.5f} {last_W:>10.5f}")

print(f"  PASS (monotone from all tested starting vertices): {n_pass}/{len(test_primes)}")
print(f"  expected: {len(test_primes)}/{len(test_primes)} (18/18 per 238d)")
print("  matches" if n_pass == len(test_primes) else f"  differs: {n_pass}/{len(test_primes)} passed")


# =============================================================================
# (f) Spectral gap under surgery: normalised Laplacian, full graph vs core,
#     at q = 2,3,5,7 on B_q(167) -- stands on: 240c_ym_gap_ratio_color_factor.sage
# =============================================================================
def ricci_surgery_gap(p_val, q, dt=0.05, max_steps=800, recompute_every=50):
    B = BrandtModule(p_val).hecke_matrix(q)
    nn = B.nrows()
    G = build_graph(B)
    if not G.is_connected():
        return None
    edges_list = list(G.edges(labels=False))
    dist_cache = {}
    for i in range(nn):
        for j in range(nn):
            dist_cache[(i,j)] = G.distance(i,j) if i != j else 0

    P_full = Matrix(RDF, B) / float(q+1)
    L_full = identity_matrix(RDF, nn) - P_full
    full_eigs = sorted([float(e.real()) for e in L_full.eigenvalues()])
    gap_full = full_eigs[1]

    W = Matrix(RDF, B)
    kappas = {}
    for (i,j) in edges_list:
        kappas[(i,j)] = ollivier_curvature_lp(W, i, j, dist_cache)
    for step in range(1, max_steps + 1):
        total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            factor = max(1e-10, 1.0 - dt * kap)
            W[ii,jj] *= factor
            W[jj,ii] *= factor
        total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(nn):
                for jj in range(nn):
                    W[ii,jj] *= s
        if step % recompute_every == 0:
            new_kappas = {}
            for (i,j) in edges_list:
                if W[i,j] > 1e-15:
                    new_kappas[(i,j)] = ollivier_curvature_lp(W, i, j, dist_cache)
            kappas = new_kappas
    max_w = max(W[i,j] for (i,j) in edges_list)
    threshold = max_w * 1e-6
    alive = [(i,j) for (i,j) in edges_list if W[i,j] >= threshold]
    G_cut = Graph(nn)
    for (i,j) in alive:
        G_cut.add_edge(i, j)
    components = sorted(G_cut.connected_components(), key=lambda c: -len(c))
    core = sorted(components[0])
    nc = len(core)

    B_core = Matrix(ZZ, nc, nc)
    for i_idx, i in enumerate(core):
        for j_idx, j in enumerate(core):
            B_core[i_idx, j_idx] = B[i, j]
    core_degs = [sum(int(B_core[i,j]) for j in range(nc)) for i in range(nc)]
    P_core = Matrix(RDF, nc, nc)
    for i in range(nc):
        if core_degs[i] > 0:
            for j in range(nc):
                P_core[i,j] = float(B_core[i,j]) / float(core_degs[i])
    L_core = identity_matrix(RDF, nc) - P_core
    core_eigs = sorted([float(e.real()) for e in L_core.eigenvalues()])
    gap_core = core_eigs[1]

    return {'q': q, 'dim': nn, 'core_size': nc,
            'gap_full': gap_full, 'gap_core': gap_core,
            'ratio': gap_core / gap_full if gap_full > 0 else 0}

print()
print("=" * 78)
print("(f) SPECTRAL GAP UNDER SURGERY, B_q(167), q = 2,3,5,7")
print("=" * 78)

force_map = {2: 'EM', 3: 'strong', 5: 'weak', 7: 'gravity'}
expected_ratio = {2: 1.8382, 3: 1.1957, 5: 1.0028, 7: 1.0}
gap_results = {}
print(f"  {'q':>2} {'force':>7} {'dim':>4} {'core':>4} {'gap_full':>9} {'gap_core':>9} {'ratio':>8} {'expected':>9}")
for q in [2, 3, 5, 7]:
    r = ricci_surgery_gap(167, q)
    gap_results[q] = r
    tag = 'matches' if abs(r['ratio'] - expected_ratio[q]) < 5e-3 else 'differs'
    print(f"  {q:>2} {force_map[q]:>7} {r['dim']:>4} {r['core_size']:>4} "
          f"{r['gap_full']:>9.5f} {r['gap_core']:>9.5f} {r['ratio']:>8.4f} "
          f"{expected_ratio[q]:>9.4f}  {tag}")

print()
print(f"  q=2 (EM) ratio = {gap_results[2]['ratio']:.4f} ; expected 1.84x")
print(f"  q=3 (strong) ratio = {gap_results[3]['ratio']:.4f} ; expected 1.20x")

print()
print("END 18_ricci_flow_munch_entropy.sage")
