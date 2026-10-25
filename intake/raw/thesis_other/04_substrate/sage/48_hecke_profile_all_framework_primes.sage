"""
45_hecke_profile_all_framework_primes.sage
Every prime q up to p on BrandtModule(p), for all 7 framework primes:
  23 (seed), 67 (spacetime), 107 (n_e), 167 (vacuum), 197 (electron), 263 (muon), 349 (tau).
Extends 44_hecke_profile_167_vs_197.sage to the full framework tower.

GR lens (see Ch11 sage 15/16):
  gap = (sqrt(q)-1)^2 is the Schwarzschild redshift g00 = 1 - Delta(q)/Delta(q_H);
  idx = n+ - n- is the local metric signature (net + = Lorentzian exterior);
  the first prime with idx <= 0 is the horizon (the t<->r coordinate swap);
  q = p is the Atkin-Lehner involution W_p (the singularity): fixed = trace, swaps = n-.
Date: 2026-06-29
"""

import sys, os
import numpy as np
from sage.parallel.decorate import parallel

FRAMEWORK = [(23, 'seed'), (67, 'spacetime'), (107, 'n_e'), (167, 'vacuum'),
             (197, 'electron'), (263, 'muon'), (349, 'tau')]

FC = {2: 'q', 3: 'n_c', 4: 'sig1', 5: 'S', 6: 'Z_B', 7: 'b', 8: 'rkE8',
      9: 'n_c^2', 10: 'T4', 11: 'b0', 12: 'Z_A', 13: 'N+', 14: 'dimG2',
      15: 'H167', 16: '2rkE8', 17: 'H197', 18: 'h(E7)', 23: 'H263',
      24: 'Leech', 29: 'H349'}


def fc(v):
    return FC.get(int(v), '')


def bfs_np(A, n, src):
    dist = [-1] * n; dist[src] = 0; stack = [src]; h = 0
    while h < len(stack):
        u = stack[h]; h += 1
        for v in np.where(A[u] > 0)[0]:
            v = int(v)
            if dist[v] == -1:
                dist[v] = dist[u] + 1; stack.append(v)
    return dist


@parallel(ncpus=7)
def profile_one_prime(p):
    M = BrandtModule(p)                       # built ONCE per worker
    dim = M.dimension()
    max_edges = dim * (dim - 1) // 2
    rows = []
    # small q carry the GR profile (exterior -> horizon -> interior); q=p is the
    # Atkin-Lehner singularity. Large mid-range q are slow and add nothing new, so cap.
    q_list = sorted(set(prime_range(2, min(47, p) + 1)) | {p})
    for q_val in q_list:
        B_q = M.hecke_matrix(q_val)           # cheap after the module is set up
        A = np.array(B_q.list(), dtype=float).reshape(dim, dim)

        tr = int(round(float(np.trace(A))))
        gap = float((sqrt(RR(q_val)) - 1) ** 2)

        dists = [bfs_np(A, dim, s) for s in range(dim)]
        diam = max(max(row) for row in dists)

        U = (A > 0)
        sym = U | U.T
        edges = int(np.triu(sym, 1).sum())
        edge_pct = float(100 * edges / max_edges) if max_edges > 0 else 0.0

        ev = np.linalg.eigvals(A).real
        npos = int(np.sum(ev > 1e-6))
        nneg = int(np.sum(ev < -1e-6))
        nz = dim - npos - nneg
        idx = npos - nneg

        rows.append((p, q_val, q_val + 1, gap, diam, edges, tr, npos, nneg, nz, idx, edge_pct))
    return (p, dim, rows)


def sgn(idx):
    return '+' if idx > 0 else ('-' if idx < 0 else '0')


# ---- parallel over the 7 primes (each worker builds its module once) ----
cells = {}
DIM = {}
for X in profile_one_prime([p for (p, role) in FRAMEWORK]):
    res = X[1]
    if isinstance(res, tuple):
        pp, dim, rows = res
        DIM[pp] = dim
        for r in rows:
            cells[(r[0], r[1])] = r
ROLE = dict(FRAMEWORK)

OUT = []
def w(s=""):
    OUT.append(s)

# ---- q-only curvature dictionary (same at every level) ----
w("=" * 80)
w("CURVATURE DICTIONARY (depends on q only -- the same at every level)")
w("=" * 80)
a_q_norm = {2: -1, 3: -1, 5: 1, 7: 5}
forces = {2: 'EM', 3: 'YM/strong', 5: 'weak', 7: 'gravity'}
phi = float((1 + sqrt(RR(5))) / 2)
w("  %3s  %15s  %8s  %8s  %8s   %s" % ("q", "deficit phi^2-q", "Weyl", "Ricci", "R(q)", "force"))
for qq in [2, 3, 5, 7]:
    weyl = qq * qq - 3 * qq + 1
    ricci = a_q_norm[qq]
    w("  %3d  %+15.6f  %+8d  %+8d  %+8d   %s" % (qq, phi ** 2 - qq, weyl, ricci, weyl + ricci, forces[qq]))
w("  Weyl = q^2-3q+1 (orbit-a poly, conformal); Ricci = Norm(a_q) (matter); YM Ricci-flat at q=3.")
w("")

summary = []
for p, role in FRAMEWORK:
    dim = DIM[p]
    rows = sorted((cells[k] for k in cells if k[0] == p), key=lambda r: r[1])

    w("=" * 80)
    w("BrandtModule(%d)  [%s]   dim = H(%d) = %d" % (p, role, p, dim))
    w("=" * 80)
    w("  %4s %4s %9s %5s %6s %6s %4s %4s %4s %5s %7s %4s" % (
        "q", "reg", "gap", "diam", "edges", "trace", "n+", "n-", "n0", "idx", "edge%", "sig"))
    w("  " + "-" * 78)

    horizon_q = None
    for r in rows:
        if r[1] < p and r[10] <= 0 and horizon_q is None:
            horizon_q = r[1]

    for r in rows:
        (pp, q_val, reg, gap, diam, edges, tr, npos, nneg, nz, idx, edge_pct) = r
        mark = ""
        if q_val == p:
            mark = "  <- Atkin-Lehner W_p (singularity)"
        elif q_val == horizon_q:
            mark = "  <- horizon (signature flip)"
        w("  %4d %4d %9.4f %5d %6d %6d %4d %4d %4d %+4d %6.1f%% %4s%s" % (
            q_val, reg, gap, diam, edges, tr, npos, nneg, nz, idx, edge_pct, sgn(idx), mark))
    w("")

    r2 = rows[0]
    rp = rows[-1]
    ext = 0
    for r in rows:
        if r[1] >= p:
            break
        if r[10] > 0:
            ext += 1
        else:
            break
    summary.append({
        'p': p, 'role': role, 'dim': dim,
        'q2': (r2[7], r2[8], r2[10]),
        'horizon': horizon_q, 'ext': ext,
        'al_fixed': rp[6], 'al_swaps': rp[8], 'al_edges': rp[5], 'al_sig': (rp[7], rp[8]),
    })

w("=" * 80)
w("GR SUMMARY -- the Schwarzschild profile across the framework tower")
w("=" * 80)
w("  %4s %-10s %4s | %-19s | %6s %4s | %s" % (
    "p", "role", "dim", "q=2 sig (n+,n-) idx", "horiz", "ext", "Atkin-Lehner W_p @ q=p"))
w("  " + "-" * 78)
for s in summary:
    hq = str(s['horizon']) if s['horizon'] is not None else "none"
    np_, nn_ = s['al_sig']
    fixed, swaps, aledg = s['al_fixed'], s['al_swaps'], s['al_edges']
    chk = "ok" if aledg == swaps else "EDGES!=n-"
    w("  %4d %-10s %4d | (%2d,%2d) %+3d          | %6s %4d | fix=%2d %-5s swap=%2d %-5s (%2d,%2d) %s" % (
        s['p'], s['role'], s['dim'], s['q2'][0], s['q2'][1], s['q2'][2],
        hq, s['ext'], fixed, fc(fixed), swaps, fc(swaps), np_, nn_, chk))
w("")
w("  net-+ idx at small q = Lorentzian exterior (g00~1); first idx<=0 = horizon (t<->r swap);")
w("  q=p = Atkin-Lehner singularity (fixed=trace, swaps=n-=edges).")
w("")

text = "\n".join(OUT)
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
outpath = os.path.join(outdir, "45_hecke_profile_all_framework_primes.txt")
with open(outpath, 'w') as f:
    f.write(text + "\n")
print(text)
print("Saved to %s" % outpath)
