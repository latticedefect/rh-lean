# =============================================================================
# Receipt 241b: TWY decay rate ↔ thermal prime L_8 = 47
# =============================================================================
#
# The Ricci flow decay rate ε = 0.644 (receipt 241).
# The thermal prime L_8 = 47.
# The E_8 Coxeter number h(E_8) = 30.
#
# Question: is ε = h(E_8)/L_8 = 30/47 = 0.63830...?
#
# If so: the Boltzmann thermal depth × Ricci flow rate = Coxeter number,
# meaning the geometric compression rate and the thermal IR scale are
# locked together through the E_8 helical period.
#
# This script: re-run the Ricci flow with much finer time steps to
# check if ε converges to 30/47 as dt → 0.
# =============================================================================

from sage.all import *
import numpy as np

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
phi = (1 + sqrt(RDF(5))) / 2

print("=" * 70)
print("TWY DECAY RATE vs THERMAL PRIME")
print("=" * 70)
print()
print(f"Target: h(E_8)/L_8 = 30/47 = {float(30/47):.10f}")
print(f"phi = {float(phi):.10f}")
print(f"1/phi = {float(1/phi):.10f}")
print(f"log(phi) = {float(log(phi)):.10f}")
print()

# ── Ollivier-Ricci curvature ──────────────────────────────────────────────
from collections import deque

def bfs_dist(src, adj, sz):
    dist = [-1] * sz
    dist[src] = 0
    queue = deque([src])
    while queue:
        node = queue.popleft()
        for nbr in range(sz):
            if adj[node, nbr] > 0 and dist[nbr] == -1:
                dist[nbr] = dist[node] + 1
                queue.append(nbr)
    return dist

def ollivier_curvature(B_mat, u, v):
    nn = B_mat.nrows()
    mu_u = vector(RDF, [B_mat[u, w] / 3.0 for w in range(nn)])
    mu_v = vector(RDF, [B_mat[v, w] / 3.0 for w in range(nn)])
    supp_u = [i for i in range(nn) if mu_u[i] > 1e-12]
    supp_v = [j for j in range(nn) if mu_v[j] > 1e-12]
    all_dists = {}
    for s in set(supp_u + supp_v):
        all_dists[s] = bfs_dist(s, B_mat, nn)
    from sage.numerical.mip import MixedIntegerLinearProgram
    lp = MixedIntegerLinearProgram(maximization=False)
    f = lp.new_variable(nonnegative=True)
    lp.set_objective(sum(all_dists[i][j] * f[i, j]
                         for i in supp_u for j in supp_v
                         if all_dists[i][j] >= 0))
    for i in supp_u:
        lp.add_constraint(sum(f[i, j] for j in supp_v) == mu_u[i])
    for j in supp_v:
        lp.add_constraint(sum(f[i, j] for i in supp_u) == mu_v[j])
    W1 = float(lp.solve())
    d_uv = all_dists[u][v]
    return 1.0 - W1 / d_uv if d_uv > 0 else 0.0

edges = []
for i in range(n):
    for j in range(i + 1, n):
        if B[i, j] > 0:
            edges.append((i, j))

curvatures = {}
for (u, v) in edges:
    curvatures[(u, v)] = ollivier_curvature(B, u, v)

shed_vertices = {0, 11, 12}
core_vertices = set(range(n)) - shed_vertices
core_shed_edges = [(u, v) for (u, v) in edges
                   if (u in shed_vertices) != (v in shed_vertices)]

print(f"Core-shed edges: {core_shed_edges}")
print(f"Curvatures: " + ", ".join("(%d,%d):%.4f" % (e[0], e[1], curvatures[e]) for e in core_shed_edges))
print()

# ── Convergence test: ε as dt → 0 ────────────────────────────────────────
print("CONVERGENCE TEST: fitted ε vs dt")
print(f"{'dt':>10s} | {'ε_fitted':>12s} | {'ε - 30/47':>12s} | {'rel err':>10s}")
print("-" * 55)

target = float(30) / float(47)

for dt in [0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]:
    n_steps = int(20.0 / dt)
    total_w0 = float(len(edges))

    weights = {e: 1.0 for e in edges}
    time_series = []
    cs_series = []

    for step in range(n_steps + 1):
        t = step * dt
        cs = sum(weights[e] for e in core_shed_edges)
        time_series.append(t)
        cs_series.append(cs)

        if step < n_steps:
            new_w = {}
            for e in edges:
                k = curvatures[e]
                new_w[e] = weights[e] * (1.0 - dt * k)
            total_new = sum(new_w.values())
            scale = total_w0 / total_new
            weights = {e: w * scale for e, w in new_w.items()}

    # Fit from t=2 to t=18 (avoid transient and numerical floor)
    ts = np.array(time_series)
    ws = np.array(cs_series)
    mask = (ts >= 2.0) & (ts <= 18.0) & (ws > 1e-10)
    ts_fit = ts[mask]
    ws_fit = ws[mask]
    log_ws = np.log(ws_fit)
    coeffs = np.polyfit(ts_fit, log_ws, 1)
    eps = -coeffs[0]
    diff = eps - target
    rel = diff / target
    print(f"{dt:10.4f} | {eps:12.8f} | {diff:+12.8f} | {rel:+10.6f}")

print()
print(f"Target 30/47 = {target:.10f}")
print()

# ── Physical interpretation ───────────────────────────────────────────────
print("=" * 70)
print("INTERPRETATION")
print("=" * 70)
print()

# Time to reach thermal scale
t_thermal = 47 * float(log(phi)) / target
print(f"If ε = 30/47:")
print(f"  Time for e^(-ε·t) = φ^(-47):")
print(f"    e^(-ε·t) = φ^(-47) = e^(-47·ln φ)")
print(f"    t = 47·ln(φ)/ε = 47·{float(log(phi)):.6f}/({target:.6f})")
print(f"    t = {t_thermal:.6f}")
print(f"    = 47²·ln(φ)/30 = {47*47*float(log(phi))/30:.6f}")
print()

# What if ε = 30/47 exactly?
# Then L_8 · ε = h(E_8): the thermal depth × decay rate = Coxeter number
print(f"  L_8 · ε = 47 · (30/47) = 30 = h(E_8)")
print(f"  The thermal depth × Ricci flow rate = E_8 Coxeter number")
print()

# Other framework numbers near ε
print("NEARBY FRAMEWORK RATIOS:")
candidates = [
    ("30/47 = h(E_8)/L_8", 30.0/47),
    ("2/π", 2.0/float(pi)),
    ("ln(φ+1) = ln(1+φ)", float(log(1 + phi))),
    ("1/φ = φ-1", float(1/phi)),
    ("S/(Z_B+S/n_c) = 5/(6+5/3)", 5.0/(6 + 5.0/3)),
    ("n_c/(S-1/n_c) = 3/(5-1/3)", 3.0/(5 - 1.0/3)),
    ("2·ln(φ)", 2*float(log(phi))),
    ("Z_B/σ₁² = 6/16", 6.0/16),
    ("b/σ₁·1/n_c = 7/12", 7.0/12),
    ("19/30 = H(167)/h(E_8)", 19.0/30),
    ("(q+1)/S = 3/5", 3.0/5),
]

# Get best ε from finest run
eps_best = None
for dt_test in [0.001]:
    n_steps_t = int(20.0 / dt_test)
    ww = {e: 1.0 for e in edges}
    tw0 = float(len(edges))
    tts = []
    css = []
    for step in range(n_steps_t + 1):
        t = step * dt_test
        cs = sum(ww[e] for e in core_shed_edges)
        tts.append(t)
        css.append(cs)
        if step < n_steps_t:
            nw = {}
            for e in edges:
                k = curvatures[e]
                nw[e] = ww[e] * (1.0 - dt_test * k)
            tn = sum(nw.values())
            sc = tw0 / tn
            ww = {e: w * sc for e, w in nw.items()}
    tts = np.array(tts)
    css = np.array(css)
    mask = (tts >= 2.0) & (tts <= 18.0) & (css > 1e-10)
    coeffs = np.polyfit(tts[mask], np.log(css[mask]), 1)
    eps_best = -coeffs[0]

print(f"\nBest ε (dt=0.001) = {eps_best:.10f}")
print()
for label, val in sorted(candidates, key=lambda x: abs(x[1] - eps_best)):
    diff_pct = (val - eps_best) / eps_best * 100
    print(f"  {label:40s} = {val:.10f}  ({diff_pct:+.4f}%)")
print()

# ── Connection to Boltzmann ───────────────────────────────────────────────
print("=" * 70)
print("BOLTZMANN CONNECTION")
print("=" * 70)
print()
print("The Boltzmann constant (Ch12 §12.1.2):")
print(f"  k_B = m_e c² · (m_6/m_5) · φ^(-47)")
print(f"  The thermal depth is L_8 = 47")
print()
print("The Ricci flow IS gravity (§4.6.6): it strips degrees of freedom")
print("from UV to IR. The W-entropy (Zamolodchikov c-function) decreases")
print("monotonically. The rate at which gravity strips = ε.")
print()
print("If ε = h(E_8)/L_8 = 30/47:")
print("  → The gravity compression rate and the thermal IR scale")
print("    are locked through the E_8 helical period")
print("  → One full helical turn (30 frustration layers) at rate ε")
print("    takes time 30/ε = L_8 = 47")
print("  → The thermal depth IS the time for one helical turn")
print("    of the E_8 frustration at the Ricci flow rate")
print("  → Boltzmann's constant is exponentially suppressed")
print("    by exactly one helical turn: φ^(-47) = φ^(-L_8)")
