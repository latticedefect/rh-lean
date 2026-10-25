"""
23_raw_hecke_calculation.sage
CALCULATION (not analysis). For every framework prime p in {23,67,107,167,197,263,349}
and every prime q in [2, p], compute and SAVE THE RAW DATA of B_q(p):
  - the full Hecke matrix entries (the ground truth -- everything derives from this)
  - eigenvalues
  - walk counts sigma_k = Tr(B^k), k=1..6 (exact)
  - per-edge Ollivier-Ricci curvature (Wasserstein-1)  [the expensive part]

Each (p,q) cell is written to its OWN file the MOMENT it finishes (atomic tmp+rename),
so a kill/crash loses at most the in-flight cells. RESUMABLE: cells whose file already
exists are skipped, so re-running continues where it stopped. All analysis is post-processing
of these raw files -- the LPs never run twice.
2026-06-29.
"""
import numpy as np, os, json
from scipy.optimize import linprog
from sage.parallel.decorate import parallel

FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]   # incl 47 = L_8 (Boltzmann / baryon-asymmetry prime)
OUTDIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
os.makedirs(OUTDIR, exist_ok=True)


def bfs(A, n, src):
    d = [-1]*n; d[src]=0; st=[src]; h=0
    while h < len(st):
        u=st[h]; h+=1
        for v in np.where(A[u]>0)[0]:
            v=int(v)
            if d[v]==-1: d[v]=d[u]+1; st.append(v)
    return d


@parallel(ncpus=7)
def cell(p, q):
    fn = os.path.join(OUTDIR, "p%d_q%d.json" % (p, q))
    if os.path.exists(fn):
        return (p, q, "skip")
    M = BrandtModule(p); n = M.dimension()
    B = M.hecke_matrix(q)
    Mat = [[int(B[i, j]) for j in range(n)] for i in range(n)]          # RAW ground truth
    walks = [int((B**k).trace()) for k in range(1, 7)]                  # exact walk counts
    charpoly = [int(c) for c in B.charpoly().list()]                    # EXACT spectrum (charpoly coeffs, low->high)
    A = np.array(Mat, dtype=float)
    eigs = sorted([float(e.real) for e in np.linalg.eigvals(A)], reverse=True)   # numeric spectrum
    dm = [bfs(A, n, s) for s in range(n)]
    cost = np.array([float(dm[i][j]) for i in range(n) for j in range(n)])
    Aeq = np.zeros((2*n, n*n))
    for i in range(n):
        for j in range(n):
            Aeq[i, i*n+j] = 1.0; Aeq[n+j, i*n+j] = 1.0
    edges = []
    for u in range(n):
        for v in range(u+1, n):
            if A[u, v] > 0 or A[v, u] > 0:
                beq = np.concatenate([A[u]/(q+1.0), A[v]/(q+1.0)])
                r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*(n*n), method='highs')
                edges.append([u, v, int(A[u, v]), int(A[v, u]), int(dm[u][v]), float(1.0 - r.fun)])
    data = {"p": int(p), "q": int(q), "dim": int(n), "regularity": int(q + 1),
            "matrix": Mat, "charpoly_coeffs": charpoly, "eigenvalues": eigs, "walk_counts_sigma_k": walks,
            "edge_cols": ["u", "v", "B[u,v]", "B[v,u]", "dist", "kappa"], "edges": edges}
    tmp = fn + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f)
    os.replace(tmp, fn)                                                 # atomic
    return (p, q, "done")


inputs = [(p, q) for p in FRAMEWORK for q in prime_range(2, p + 1)]
done = skip = fail = 0
for X in cell(inputs):
    r = X[1]
    if isinstance(r, tuple):
        if r[2] == "done": done += 1
        elif r[2] == "skip": skip += 1
    else:
        fail += 1
print("CELLS done=%d skip=%d fail=%d  (of %d)  raw files: %s" % (done, skip, fail, len(inputs), OUTDIR))
