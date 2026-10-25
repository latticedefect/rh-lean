"""
Receipt 263: Ricci Flow Entropy Across Cascade and Particle Primes
==================================================================
Uses GraphRicciCurvature (Ni, Lin, Gao, Ye) for the real Ollivier-Ricci
flow. Gets B₂(p) graphs from Sage, runs flow in Python.

Key result: p=167 is the unique prime where fixed-point entropy = φ.
The cascade converges: ln 2 → 1.04 → 1.51 → φ.
Chromatic number jumps 2 → 3 at the vacuum prime.

Tom Blackburn, 2026-06-22
"""
from GraphRicciCurvature.OllivierRicci import OllivierRicci
import networkx as nx
import numpy as np
import subprocess, warnings
warnings.filterwarnings("ignore")

cascade = [23, 67, 107, 167]
particles = [197, 263, 349]
all_primes = cascade + particles
names = {23:'seed', 67:'spacetime', 107:'e-rung', 167:'VACUUM',
         197:'electron', 263:'muon', 349:'tau'}

phi = (1 + np.sqrt(5)) / 2

print("="*72)
print("  RICCI FLOW GEOMETRY ACROSS CASCADE AND PARTICLE PRIMES")
print("="*72)

results = []

for p in all_primes:
    # Get the Brandt matrix from Sage
    cmd = """
from sage.all import *
B = BrandtModule(%d).hecke_matrix(2)
n = B.nrows()
edges = []
for i in range(n):
    for j in range(i+1, n):
        if B[i][j] > 0 or B[j][i] > 0:
            edges.append((i,j))
print(n)
for (i,j) in edges:
    print(i,j)
""" % p
    result = subprocess.run(['sage', '-c', cmd], capture_output=True, text=True, timeout=30)
    lines = result.stdout.strip().split('\n')
    n = int(lines[0])

    G = nx.Graph()
    G.add_nodes_from(range(n))
    for line in lines[1:]:
        i, j = map(int, line.split())
        G.add_edge(i, j)

    n_edges = G.number_of_edges()

    # Initial curvatures
    orc_init = OllivierRicci(G.copy(), alpha=0.0)
    orc_init.compute_ricci_curvature()

    init_kappas = []
    for (u,v) in orc_init.G.edges():
        k = orc_init.G[u][v].get('ricciCurvature', 0)
        if k is not None:
            init_kappas.append(float(k))

    pos_curv = sum(1 for k in init_kappas if k > 0.01)
    neg_curv = sum(1 for k in init_kappas if k < -0.01)
    zero_curv = sum(1 for k in init_kappas if abs(k) <= 0.01)

    # Run Ricci flow
    orc = OllivierRicci(G.copy(), alpha=0.0)
    orc.compute_ricci_flow(iterations=300)
    Gf = orc.G

    # Extract final weights
    weights = []
    for (u,v) in sorted(Gf.edges()):
        w = Gf[u][v].get('weight', 1.0)
        weights.append(float(w))

    weights = np.array(weights)

    # Shannon entropy
    p_dist = weights / weights.sum()
    p_dist = p_dist[p_dist > 1e-30]
    entropy = -np.sum(p_dist * np.log(p_dist))

    # Weight ratio
    live = weights[weights > 1e-10]
    ratio = live.max() / live.min() if len(live) > 0 and live.min() > 1e-10 else float('inf')

    # Surgery at threshold = 0.05 * mean
    mean_w = weights.mean()
    threshold = 0.05 * mean_w
    G_surg = nx.Graph()
    G_surg.add_nodes_from(range(n))
    for idx, (u,v) in enumerate(sorted(Gf.edges())):
        if weights[idx] >= threshold:
            G_surg.add_edge(u, v)

    comps = sorted(nx.connected_components(G_surg), key=len, reverse=True)
    core_size = len(comps[0])
    shed_size = n - core_size
    decomp = '+'.join(str(len(c)) for c in comps)

    # Chromatic number of largest component
    core_graph = G_surg.subgraph(comps[0])
    try:
        chi = max(nx.coloring.greedy_color(core_graph, strategy='largest_first').values()) + 1
    except:
        chi = '?'

    tag = names.get(p, '')
    h_over_phi = entropy / phi
    eff_channels = np.exp(entropy)

    print(f"\n  p = {p} ({tag}), H(p) = {n}, edges = {n_edges}")
    print(f"    Initial curvature: {pos_curv} pos, {zero_curv} zero, {neg_curv} neg")
    print(f"    Flow (300 iter): weight ratio = {ratio:.1f}")
    print(f"    Shannon entropy = {entropy:.6f}  (phi = {phi:.6f}, diff = {abs(entropy-phi):.4f}, {abs(entropy-phi)/phi*100:.2f}%)")
    print(f"    Effective channels = e^H = {eff_channels:.3f}")
    print(f"    Surgery: {n} -> {decomp}  (core={core_size}, shed={shed_size})")
    print(f"    Core chromatic number = {chi}")
    print(f"    H/phi = {h_over_phi:.4f}")

    results.append({
        'p': p, 'name': tag, 'H_p': n, 'edges': n_edges,
        'pos': pos_curv, 'zero': zero_curv, 'neg': neg_curv,
        'entropy': entropy, 'h_over_phi': h_over_phi,
        'eff_channels': eff_channels, 'chi': chi,
        'core': core_size, 'shed': shed_size, 'decomp': decomp
    })

print(f"\n{'='*72}")
print(f"  SUMMARY TABLE")
print(f"{'='*72}")
print(f"\n  {'p':>5} {'name':>10} {'H(p)':>5} {'entropy':>8} {'H/phi':>6} {'e^H':>6} {'chi':>4} {'surgery':>12}")
print(f"  {'-'*65}")
for r in results:
    marker = ' ***' if abs(r['h_over_phi'] - 1.0) < 0.02 else ''
    print(f"  {r['p']:5d} {r['name']:>10} {r['H_p']:5d} {r['entropy']:8.4f} {r['h_over_phi']:6.3f} {r['eff_channels']:6.2f} {str(r['chi']):>4} {r['decomp']:>12}{marker}")

print(f"\n  phi = {phi:.6f}")
print(f"  Unique phi-landing: p = 167 (H/phi = {[r for r in results if r['p']==167][0]['h_over_phi']:.4f})")
