"""
44_hecke_profile_167_vs_197.sage
Every prime q up to p on BrandtModule(p), for p=167 and p=197.
Date: 2026-06-29
"""

import sys, os
from sage.parallel.decorate import parallel

def bfs(adj, n, src):
    dist = [-1]*n; dist[src]=0; q=[src]; h=0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(n):
            if adj[u,v] > 0 and dist[v] == -1:
                dist[v] = dist[u] + 1; q.append(v)
    return dist

@parallel(ncpus=7)
def compute_row(p, q_val):
    M = BrandtModule(p)
    dim = M.dimension()
    max_edges = dim * (dim - 1) // 2
    B_q = M.hecke_matrix(q_val)
    tr = int(B_q.trace())
    gap = float((sqrt(RR(q_val)) - 1)**2)
    dm = [bfs(B_q, dim, s) for s in range(dim)]
    diam = max(max(row) for row in dm)
    edges = sum(1 for i in range(dim) for j in range(i+1, dim) if B_q[i,j] > 0 or B_q[j,i] > 0)
    edge_pct = float(100 * edges / max_edges) if max_edges > 0 else 0
    eigs = [RR(e) for e in B_q.eigenvalues()]
    np_ = sum(1 for e in eigs if e > 0.001)
    nn = sum(1 for e in eigs if e < -0.001)
    idx = np_ - nn
    return (q_val, q_val+1, gap, diam, edges, tr, np_, nn, idx, edge_pct)

def hecke_profile(p):
    dim = BrandtModule(p).dimension()
    primes = prime_range(2, p + 1)
    inputs = [(p, q) for q in primes]
    results = {}
    for inp, out in compute_row(inputs):
        results[out[0]] = out

    print("ALL primes 2..%d on BrandtModule(%d), dim = %d" % (primes[-1], p, dim))
    print("  %4s  %4s  %8s  %5s  %6s  %6s  %4s  %4s  %5s  %6s" % (
        "q", "reg", "gap", "diam", "edges", "trace", "n+", "n-", "idx", "edge%"))
    print("  " + "-" * 65)
    for q_val in primes:
        r = results[q_val]
        print("  %4d  %4d  %8.4f  %5d  %6d  %6d  %4d  %4d  %+5d  %5.1f%%" % r)
    print()

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
outpath = os.path.join(outdir, "44_hecke_profile_167_vs_197.txt")

orig = sys.stdout
with open(outpath, 'w') as f:
    sys.stdout = f
    hecke_profile(167)
    print("\n")
    hecke_profile(197)
sys.stdout = orig

hecke_profile(167)
print("\n")
hecke_profile(197)

print("Saved to %s" % outpath)
