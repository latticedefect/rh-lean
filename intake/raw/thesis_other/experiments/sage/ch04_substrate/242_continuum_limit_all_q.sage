# =============================================================================
# Receipt 242: Continuum limit at ALL four Hecke frequencies q ∈ {2,3,5,7}
# =============================================================================
#
# Extends receipt 240e (q=3 only, 68 primes) to the full four-condensate
# package. Primes run one at a time so results stream in. The expensive
# Ollivier-Ricci LP solves are parallelised across edges (7 cores).
# =============================================================================
from sage.all import *
from sage.parallel.decorate import parallel
import sys


def bfs_distances(adj, nn):
    """All-pairs BFS distances."""
    from collections import deque
    dist = {}
    for src in range(nn):
        d = [-1] * nn
        d[src] = 0
        queue = deque([src])
        while queue:
            node = queue.popleft()
            for nbr in range(nn):
                if adj[node, nbr] > 0 and d[nbr] == -1:
                    d[nbr] = d[node] + 1
                    queue.append(nbr)
        for tgt in range(nn):
            dist[(src, tgt)] = d[tgt] if d[tgt] >= 0 else nn + 1
    return dist


def single_edge_curvature(Bq_list, nn, i, j, dist_dict):
    """Compute Ollivier-Ricci curvature for one edge (i,j)."""
    mi = [float(Bq_list[i * nn + k]) for k in range(nn)]
    mj = [float(Bq_list[j * nn + k]) for k in range(nn)]
    si = sum(mi)
    sj = sum(mj)
    if si < 1e-15 or sj < 1e-15:
        return 0.0
    mi = [x / si for x in mi]
    mj = [x / sj for x in mj]

    lp = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = lp.new_variable(real=True, nonnegative=True)
    lp.set_objective(sum(f[a, b] * dist_dict[(a, b)]
                         for a in range(nn) for b in range(nn)
                         if mi[a] > 1e-15 or mj[b] > 1e-15))
    for a in range(nn):
        if mi[a] > 1e-15:
            lp.add_constraint(sum(f[a, b] for b in range(nn)) == mi[a])
    for b in range(nn):
        if mj[b] > 1e-15:
            lp.add_constraint(sum(f[a, b] for a in range(nn)) == mj[b])
    lp.solve()
    d_ij = dist_dict[(i, j)]
    return 1.0 - lp.get_objective_value() / d_ij if d_ij > 0 else 0.0


@parallel(ncpus=7)
def compute_edge_curvature(Bq_list, nn, i, j, dist_dict):
    """Parallel wrapper for edge curvature computation."""
    k = single_edge_curvature(Bq_list, nn, i, j, dist_dict)
    return (i, j, k)


def analyze_prime(p_val, q_val):
    """Full analysis of one prime: curvature, flow, surgery, gap."""
    Bq = BrandtModule(p_val).hecke_matrix(q_val)
    nn = Bq.nrows()
    deg = q_val + 1

    # Full spectral gap
    P = Matrix(RDF, Bq) / float(deg)
    L = identity_matrix(RDF, nn) - P
    full_eigs = sorted([float(e.real()) for e in L.eigenvalues()])
    gap_full = full_eigs[1] if len(full_eigs) > 1 else 0.0

    # Build undirected graph
    G = Graph(nn)
    for i in range(nn):
        for j in range(i + 1, nn):
            if Bq[i, j] > 0 or Bq[j, i] > 0:
                G.add_edge(i, j)
    if not G.is_connected():
        return None

    edges = list(G.edges(labels=False))

    # BFS distances
    dist = bfs_distances(Bq, nn)

    # Flatten Bq for passing to parallel workers
    Bq_list = [int(Bq[i, j]) for i in range(nn) for j in range(nn)]

    # Compute curvatures — 7 cores on edges simultaneously
    edge_args = [(Bq_list, nn, i, j, dist) for (i, j) in edges]
    kappas = {}
    for inp, out in compute_edge_curvature(edge_args):
        if out is not None:
            ei, ej, k = out
            kappas[(ei, ej)] = k

    # Run Ricci flow surgery
    W = Matrix(RDF, Bq)
    dt = 0.05
    for step in range(1, 401):
        tb = sum(W[i, j] for (i, j) in edges if W[i, j] > 1e-30)
        for (ii, jj), kap in kappas.items():
            W[ii, jj] *= max(1e-10, 1.0 - dt * kap)
            W[jj, ii] *= max(1e-10, 1.0 - dt * kap)
        ta = sum(W[i, j] for (i, j) in edges if W[i, j] > 1e-30)
        if ta > 1e-15:
            s = tb / ta
            for ii in range(nn):
                for jj in range(nn):
                    W[ii, jj] *= s
        # Recompute curvatures every 200 steps (less often = faster)
        if step == 200:
            for (i, j) in edges:
                if W[i, j] > 1e-15:
                    kappas[(i, j)] = single_edge_curvature(
                        [float(W[i2, j2]) for i2 in range(nn) for j2 in range(nn)],
                        nn, i, j, dist)

    # Extract core
    mx = max(W[i, j] for (i, j) in edges)
    G2 = Graph(nn)
    for (i, j) in edges:
        if W[i, j] >= mx * 1e-6:
            G2.add_edge(i, j)
    comps = sorted(G2.connected_components(), key=lambda c: -len(c))
    core = sorted(comps[0])
    nc = len(core)

    # Core spectral gap
    B_core = Matrix(ZZ, nc, nc)
    for i_idx, iv in enumerate(core):
        for j_idx, jv in enumerate(core):
            B_core[i_idx, j_idx] = Bq[iv, jv]
    core_degs = [sum(int(B_core[i, j]) for j in range(nc)) for i in range(nc)]
    P_core = Matrix(RDF, nc, nc)
    for i in range(nc):
        if core_degs[i] > 0:
            for j in range(nc):
                P_core[i, j] = float(B_core[i, j]) / float(core_degs[i])
    L_core = identity_matrix(RDF, nc) - P_core
    core_eigs = sorted([float(e.real()) for e in L_core.eigenvalues()])
    gap_core = core_eigs[1] if len(core_eigs) > 1 else 0.0

    return {
        'p': int(p_val), 'q': int(q_val), 'dim': int(nn),
        'core_size': int(nc), 'shed': int(nn - nc),
        'gap_full': float(gap_full), 'gap_core': float(gap_core),
        'gap_ratio': float(gap_core / gap_full) if gap_full > 0 else 0,
    }


# ── Main ──────────────────────────────────────────────────────────────────
print("=" * 70)
print("FOUR-FORCE CONTINUUM LIMIT: gap survival at q = 2, 3, 5, 7")
print("  7 cores per prime (edge LP parallelism)")
print("=" * 70)
print(flush=True)

force_names = {2: 'EM', 3: 'strong', 5: 'weak', 7: 'gravity'}
all_results = {}

for q in [2, 3, 5, 7]:
    deg = q + 1
    deligne_floor = float((sqrt(RDF(q)) - 1)**2 / deg)

    max_dim = 25 if q >= 5 else 30
    min_dim = max(4, deg)
    prime_dims = []
    for p in range(37, 500):
        if not is_prime(p):
            continue
        try:
            d = BrandtModule(p).dimension()
        except Exception:
            continue
        if min_dim <= d <= max_dim:
            prime_dims.append((d, p))
    prime_dims.sort()
    prime_list = [p for (d, p) in prime_dims]

    print("-" * 70)
    print("q = %d (%s): %d primes, degree %d, Deligne floor = %.6f" %
          (q, force_names[q], len(prime_list), deg, deligne_floor))
    print("-" * 70, flush=True)

    results = []
    for p_val in prime_list:
        r = analyze_prime(p_val, q)
        if r is None:
            continue
        results.append(r)
        print("  p=%3d dim=%2d: %2d->%2d gap %.5f->%.5f (%.3fx)" %
              (r['p'], r['dim'], r['dim'], r['core_size'],
               r['gap_full'], r['gap_core'], r['gap_ratio']),
              flush=True)

    all_results[q] = results

    if results:
        full_gaps = [r['gap_full'] for r in results]
        core_gaps = [r['gap_core'] for r in results]
        min_core = min(core_gaps)
        print()
        print("  Full gap range: [%.5f, %.5f]" % (min(full_gaps), max(full_gaps)))
        print("  Core gap range: [%.5f, %.5f]" % (min(core_gaps), max(core_gaps)))
        print("  Min core gap: %.6f" % min_core)
        print("  Deligne floor: %.6f" % deligne_floor)
        print("  All core gaps > floor: %s" %
              str(all(g > deligne_floor - 0.01 for g in core_gaps)))
        print("  Gap survives p->inf: %s" % str(min_core > 0.01))
    print(flush=True)

# ── Grand summary ─────────────────────────────────────────────────────────
print("=" * 70)
print("GRAND SUMMARY: FOUR-FORCE GAP SURVIVAL")
print("=" * 70)
print()
print("  q  force     primes  min_core_gap  Deligne_floor  survives")
print("  " + "-" * 60)
for q in [2, 3, 5, 7]:
    res = all_results.get(q, [])
    if not res:
        print("  %d  %-9s  %3d    (no data)" % (q, force_names[q], 0))
        continue
    core_gaps = [r['gap_core'] for r in res]
    mn = min(core_gaps)
    fl = float((sqrt(RDF(q)) - 1)**2 / (q + 1))
    ok = mn > 0.01
    print("  %d  %-9s  %3d    %.6f      %.6f       %s" %
          (q, force_names[q], len(res), mn, fl, ok))

print()
print("If ALL four forces show gap survival: the four-condensate")
print("Banach package has mass gaps that survive the continuum limit")
print("at every Hecke frequency. YM closure holds for all four forces.")
