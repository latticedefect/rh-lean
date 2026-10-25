"""
22_per_edge_curvature_table.sage
RAW per-edge Ollivier-Ricci curvature (Wasserstein-1) on B_2(p), every prime q<=p,
for ALL 7 framework primes {23,67,107,167,197,263,349}. ONE ROW PER EDGE per (p,q).
This is the granular per-edge data that the aggregate run (21) computed but did not save.
Columns: p  q  u  v  B[u,v]  B[v,u]  d(u,v)  kappa
2026-06-29.
"""
import numpy as np, os
from scipy.optimize import linprog
from sage.parallel.decorate import parallel

FRAMEWORK = [23, 67, 107, 167, 197, 263, 349]


def bfs(A, n, src):
    d = [-1]*n; d[src]=0; st=[src]; h=0
    while h < len(st):
        u=st[h]; h+=1
        for v in np.where(A[u]>0)[0]:
            v=int(v)
            if d[v]==-1: d[v]=d[u]+1; st.append(v)
    return d


@parallel(ncpus=7)
def per_edge(p, q):
    M = BrandtModule(p); n = M.dimension()
    B = M.hecke_matrix(q)
    A = np.array(B.list(), dtype=float).reshape(n, n)
    dm = [bfs(A, n, s) for s in range(n)]
    cost = np.array([float(dm[i][j]) for i in range(n) for j in range(n)])
    Aeq = np.zeros((2*n, n*n))
    for i in range(n):
        for j in range(n):
            Aeq[i, i*n+j] = 1.0; Aeq[n+j, i*n+j] = 1.0
    rows = []
    for u in range(n):
        for v in range(u+1, n):
            if A[u, v] > 0 or A[v, u] > 0:
                beq = np.concatenate([A[u]/(q+1.0), A[v]/(q+1.0)])
                r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*(n*n), method='highs')
                rows.append((u, v, int(A[u, v]), int(A[v, u]), dm[u][v], 1.0 - r.fun))
    return (p, q, n, rows)


inputs = [(p, q) for p in FRAMEWORK for q in prime_range(2, p + 1)]
results = {}
for X in per_edge(inputs):
    r = X[1]
    if isinstance(r, tuple):
        results[(r[0], r[1])] = r

OUT = ["# p q u v B[u,v] B[v,u] d(u,v) kappa   (raw per-edge Ollivier-Ricci, B_2(p), all framework primes, all q<=p)"]
nrows = 0; missing = []
for p in FRAMEWORK:
    for q in prime_range(2, p + 1):
        if (p, q) not in results:
            missing.append((p, q)); continue
        pp, qq, n, rows = results[(p, q)]
        OUT.append("# ---- p=%d (dim=%d)  q=%d (%d-regular)  %d edges ----" % (p, n, q, q+1, len(rows)))
        for (u, v, buv, bvu, d, kap) in rows:
            OUT.append("%d %d %d %d %d %d %d %.6f" % (p, q, u, v, buv, bvu, d, kap))
            nrows += 1

txt = "\n".join(OUT)
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
outpath = os.path.join(outdir, "22_per_edge_curvature_table.txt")
with open(outpath, "w") as f:
    f.write(txt + "\n")
print("SAVED %d edge rows across %d (p,q) cells to %s" % (nrows, len(results), outpath))
if missing:
    print("WARNING: missing cells (worker failed, re-run these): %s" % missing)
