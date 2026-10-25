"""
21_gr_curvature_all_primes_all_q.sage
COMPREHENSIVE test: is the Schwarzschild curvature structure universal across the
framework tower? Ollivier-Ricci curvature (full Wasserstein-1, no proxy) on B_2(p)
at EVERY prime q <= p, for ALL 7 framework primes {23,67,107,167,197,263,349}.

Per prime we extract: the mean-curvature sign-flip q (does it sit at q=7=b?),
the all-positive onset q (last negative edge gone -- the "curvature horizon"; does it
track N_+(p)?), and N_+(p) (the W_p Atkin-Lehner bosonic count).
Parallelized over (p,q) pairs for load balance.
2026-06-29.
"""

import sys, os
import numpy as np
from scipy.optimize import linprog
from sage.parallel.decorate import parallel

FRAMEWORK = [(23, 'seed'), (67, 'spacetime'), (107, 'n_e'), (167, 'vacuum'),
             (197, 'electron'), (263, 'muon'), (349, 'tau')]


def bfs(A, n, src):
    dist = [-1] * n; dist[src] = 0; st = [src]; h = 0
    while h < len(st):
        u = st[h]; h += 1
        for v in np.where(A[u] > 0)[0]:
            v = int(v)
            if dist[v] == -1:
                dist[v] = dist[u] + 1; st.append(v)
    return dist


@parallel(ncpus=7)
def cell(p, q):
    M = BrandtModule(p)
    n = M.dimension()
    B = M.hecke_matrix(q)
    A = np.array(B.list(), dtype=float).reshape(n, n)
    dm = [bfs(A, n, s) for s in range(n)]
    cost = np.array([float(dm[i][j]) for i in range(n) for j in range(n)])
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j] > 0 or A[j, i] > 0]
    Aeq = np.zeros((2 * n, n * n))
    for i in range(n):
        for j in range(n):
            Aeq[i, i * n + j] = 1.0
            Aeq[n + j, i * n + j] = 1.0
    ks = []
    for (u, v) in edges:
        beq = np.concatenate([A[u] / (q + 1.0), A[v] / (q + 1.0)])
        res = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * (n * n), method='highs')
        ks.append(1.0 - res.fun)
    ks = np.array(ks) if ks else np.array([0.0])
    # N_+ at q=p (Atkin-Lehner): count of +1 eigenvalues of W_p
    npe = nme = None
    if q == p:
        ev = np.linalg.eigvals(A).real
        npe = int((ev > 1e-6).sum()); nme = int((ev < -1e-6).sum())
    return (p, q, len(edges), float(ks.mean()), float(ks.min()), float(ks.max()),
            int((ks > 1e-9).sum()), int((np.abs(ks) <= 1e-9).sum()), int((ks < -1e-9).sum()),
            npe, nme)


inputs = []
for p, role in FRAMEWORK:
    for q in prime_range(2, p + 1):
        inputs.append((p, q))

cells = {}
for X in cell(inputs):
    r = X[1]
    if isinstance(r, tuple):
        cells[(r[0], r[1])] = r

OUT = []
def w(s=""):
    OUT.append(s)

w("=" * 96)
w("COMPREHENSIVE: Ollivier-Ricci curvature trajectory on B_2(p), every prime q<=p, all 7 levels")
w("=" * 96)

summary = []
for p, role in FRAMEWORK:
    qs = list(prime_range(2, p + 1))
    rows = [cells[(p, q)] for q in qs]
    # N_+(p) from the q=p Atkin-Lehner row
    Nplus = cells[(p, p)][9]
    # sign-flip: first q with <kappa> > 0
    flip = next((q for q in qs if cells[(p, q)][3] > 0), None)
    # all-positive onset: first q with zero negative edges (and q< p, the bulk graph)
    onset = next((q for q in qs if q < p and cells[(p, q)][8] == 0), None)
    bcheck = "= b=7" if flip == 7 else ("!= 7 (=%s)" % flip)
    w("")
    w("--- p=%d [%s]  dim=%d   N_+=%d ---" % (p, role, BrandtModule(p).dimension(), Nplus))
    w("  %4s %6s | %9s | %4s %4s %4s" % ("q", "edges", "<kappa>", "+", "0", "-"))
    for q in qs:
        (pp, qq, ne, km, kmn, kmx, npos, nz, nneg, _, _) = cells[(p, q)]
        tag = ""
        if q == 7:
            tag = "  <- gravity (q=b)"
        elif q == onset:
            tag = "  <- all-positive onset"
        elif q == p:
            tag = "  <- q=p (Atkin-Lehner)"
        w("  %4d %6d | %+9.4f | %4d %4d %4d%s" % (qq, ne, km, npos, nz, nneg, tag))
    w("  sign-flip at q=%s (%s);  all-positive onset at q=%s;  N_+=%d" % (flip, bcheck, onset, Nplus))
    summary.append((p, role, flip, onset, Nplus))

w("")
w("=" * 96)
w("UNIVERSALITY SUMMARY")
w("=" * 96)
w("  %4s %-10s | %-12s | %-18s | %-6s | %s" % (
    "p", "role", "sign-flip q", "all-positive onset", "N_+", "onset vs N_+"))
w("  " + "-" * 84)
for (p, role, flip, onset, Nplus) in summary:
    rel = "onset>=N_+" if (onset is not None and onset >= Nplus) else "onset<N_+"
    nearest = "(N_+ prime)" if Nplus in Integer(Nplus).prime_divisors() or is_prime(Nplus) else "(N_+ composite)"
    w("  %4d %-10s | %-12s | %-18s | %-6d | %s %s" % (
        p, role, str(flip), str(onset), Nplus, rel, nearest))
w("")
w("  Q1: is the mean-curvature sign-flip always at q=7=b (gravity)?")
w("      flips = %s" % [s[2] for s in summary])
w("  Q2: does the all-positive onset (curvature horizon) track N_+(p)?")
w("      onsets = %s  vs  N_+ = %s" % ([s[3] for s in summary], [s[4] for s in summary]))
w("")

text = "\n".join(OUT)
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
outpath = os.path.join(outdir, "21_gr_curvature_all_primes_all_q.txt")
with open(outpath, 'w') as f:
    f.write(text + "\n")
print(text)
print("Saved to %s" % outpath)
