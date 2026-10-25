"""
20_gr_curvature_trajectory_all_q.sage
The GR curvature of the radial infall, dead to rights: Ollivier-Ricci curvature
(full Wasserstein-1 optimal transport) on B_2(167) at EVERY prime q from 2 to 167
-- not the four forces only (script 08), the complete q-sweep / Schwarzschild interior.

Plus the off-[111] grading: H = 3I - B_2 mass spectrum (3 - lambda = distance below
the photon), and whether the heavy (off-[111]) modes localize on the surgery-shed
color vertices {0,11,12} that the Ricci flow removes.
2026-06-29.
"""

import sys, os
import numpy as np
from scipy.optimize import linprog
from sage.parallel.decorate import parallel

M = BrandtModule(167)
DIM = 15
SHED = {0, 11, 12}


def bfs(A, n, src):
    dist = [-1] * n; dist[src] = 0; st = [src]; h = 0
    while h < len(st):
        u = st[h]; h += 1
        for v in np.where(A[u] > 0)[0]:
            v = int(v)
            if dist[v] == -1:
                dist[v] = dist[u] + 1; st.append(v)
    return dist


def ollivier_kappas(A, q):
    n = A.shape[0]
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
        mu = A[u] / (q + 1.0)
        nu = A[v] / (q + 1.0)
        beq = np.concatenate([mu, nu])
        res = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * (n * n), method='highs')
        ks.append(1.0 - res.fun)
    diam = max(max(r) for r in dm)
    return np.array(ks), diam, len(edges)


@parallel(ncpus=7)
def row(q):
    B = M.hecke_matrix(q)
    A = np.array(B.list(), dtype=float).reshape(DIM, DIM)
    ks, diam, ne = ollivier_kappas(A, q)
    maxe = DIM * (DIM - 1) // 2
    return (q, q + 1, ne, 100.0 * ne / maxe, diam,
            float(ks.mean()), float(ks.min()), float(ks.max()),
            int((ks > 1e-9).sum()), int((abs(ks) <= 1e-9).sum()), int((ks < -1e-9).sum()),
            float((sqrt(RR(q)) - 1) ** 2))


OUT = []
def w(s=""):
    OUT.append(s)

# ---- §1 the full curvature trajectory ----
w("=" * 92)
w("(1) Ollivier-Ricci curvature trajectory on B_2(167) -- EVERY prime q in [2,167]")
w("=" * 92)
w("  %4s %4s %6s %6s %5s | %9s %8s %8s | %4s %4s %4s | %9s" % (
    "q", "reg", "edges", "edge%", "diam", "<kappa>", "k_min", "k_max", "+", "0", "-", "gap"))
w("  " + "-" * 90)

primes = prime_range(2, 168)
res = {}
for X in row(primes):
    r = X[1]
    if isinstance(r, tuple):
        res[r[0]] = r

prev_sign = None
crossings = []
for q in primes:
    (qq, reg, ne, epct, diam, kmean, kmin, kmax, npos, nz, nneg, gap) = res[q]
    forces = {2: "EM", 3: "strong", 5: "weak", 7: "gravity"}
    tag = "  <- " + forces[q] if q in forces else ""
    w("  %4d %4d %6d %5.1f%% %5d | %+9.4f %+8.4f %+8.4f | %4d %4d %4d | %9.3f%s" % (
        qq, reg, ne, epct, diam, kmean, kmin, kmax, npos, nz, nneg, gap, tag))
    s = 1 if kmean > 0 else (-1 if kmean < 0 else 0)
    if prev_sign is not None and s != 0 and prev_sign != 0 and s != prev_sign:
        crossings.append(q)
    if s != 0:
        prev_sign = s

w("")
w("  mean-curvature sign changes at q = %s" % crossings)
w("  q=2 (EM) <kappa> = %.4f   q=7 (gravity) <kappa> = %.4f   (cross-check vs script 08)" % (
    res[2][5], res[7][5]))
kmeans = [res[q][5] for q in primes]
w("  trajectory: starts %.4f (EM), ends %.4f (q=163, deep interior)" % (kmeans[0], res[163][5]))
w("  max <kappa> = %.4f at q = %d" % (max(kmeans), primes[int(np.argmax(kmeans))]))
w("")

# ---- §2 off-[111] mass grading and surgery localization ----
w("=" * 92)
w("(2) off-[111] grading: H = 3I - B_2  (mass = 3 - lambda = distance below the photon)")
w("=" * 92)
B2 = M.hecke_matrix(2)
A2 = np.array(B2.list(), dtype=float).reshape(DIM, DIM)
evals, evecs = np.linalg.eig(A2)           # right eigenvectors (B_2 not symmetric)
order = np.argsort(-evals.real)
evals = evals[order].real
evecs = evecs[:, order]

masses = []
shed_wts = []
w("  %4s  %9s  %9s  %12s  %s" % ("idx", "lambda", "mass 3-l", "shed-weight", "kind"))
w("  " + "-" * 64)
for i in range(DIM):
    lam = evals[i]
    mass = 3.0 - lam
    v = np.abs(evecs[:, i]) ** 2
    v = v / v.sum()
    shed_w = float(sum(v[k] for k in SHED))
    kind = "PHOTON [111]" if abs(lam - 3) < 1e-6 else "cuspidal (off-[111])"
    masses.append(mass); shed_wts.append(shed_w)
    w("  %4d  %+9.4f  %+9.4f  %12.4f  %s" % (i, lam, mass, shed_w, kind))

# correlation between mass and shed-localization, over the cuspidal modes
cusp = [i for i in range(DIM) if abs(evals[i] - 3) >= 1e-6]
cm = np.array([masses[i] for i in cusp])
cs = np.array([shed_wts[i] for i in cusp])
if cm.std() > 0 and cs.std() > 0:
    corr = float(np.corrcoef(cm, cs)[0, 1])
else:
    corr = float('nan')
w("")
w("  shed = color markers {0,11,12} the Ricci flow removes (surgery 15=12+3).")
w("  Pearson corr( mass , shed-weight ) over 14 cuspidal modes = %+.3f" % corr)
w("  mean shed-weight: light half (mass<median) = %.4f, heavy half = %.4f" % (
    float(np.mean([shed_wts[i] for i in cusp if masses[i] < np.median(cm)])),
    float(np.mean([shed_wts[i] for i in cusp if masses[i] >= np.median(cm)]))))
w("  uniform shed-weight (if delocalized) would be 3/15 = %.4f" % (3.0 / 15))
w("")

text = "\n".join(OUT)
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
outpath = os.path.join(outdir, "20_gr_curvature_trajectory_all_q.txt")
with open(outpath, 'w') as f:
    f.write(text + "\n")
print(text)
print("Saved to %s" % outpath)
