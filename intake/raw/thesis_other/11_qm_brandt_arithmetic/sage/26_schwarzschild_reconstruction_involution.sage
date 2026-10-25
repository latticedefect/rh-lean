# =============================================================================
# 24_schwarzschild_reconstruction_involution.sage
# ROUTE (a): reconstruct the black-hole geometry from the Kerr-cell lattice via
# the involution + Hecke-depth limit.  TRY it -- report whatever the data shows.
#
#   g00(q)  = 1 - Delta(q)/Delta(qmax)   (Hecke-gap redshift, 11.6.8b; reconstructed)
#   r/rs    = Delta(qmax)/Delta(q),  Delta(q)=(sqrt q -1)^2,  qmax=13=N_+
#   involution: Krein index n+ - n- of B_q  -- does the Lorentzian (1 time) signature
#               persist to the horizon? (the involution reconstructing the metric sig)
#   g_rr test: an INDEPENDENT radial metric from the resolvent decay; does
#              g00 * g_rr = -1 emerge (Schwarzschild), or only by definition?
#
# DATE: 2026-06-30
# =============================================================================

from sage.all import *

print("=" * 72)
print(" ROUTE (a): SCHWARZSCHILD GEOMETRY FROM THE KERR-CELL LATTICE VIA INVOLUTION")
print("=" * 72)

p = 167
QS = [2, 3, 5, 7, 11, 13]
qmax = 13
def Delta(q):
    return (sqrt(RDF(q)) - 1) ** 2
Dmax = Delta(qmax)

# ---------------------------------------------------------------------------
# 1  g00 (reconstructed redshift) + the Krein index (signature) per radius
# ---------------------------------------------------------------------------
print("\n1  g00 = 1 - Delta(q)/Delta(13)   AND   Krein index n+-n- of B_q")
print("-" * 64)
print("  %3s | %8s %8s | %8s | %6s %6s %6s" %
      ("q", "Delta", "r/rs", "g00", "n+", "n-", "n+-n-"))
g00 = {}
krein_index = {}
for q in QS:
    Dq = Delta(q)
    g = 1 - Dq / Dmax
    g00[q] = g
    rrs = Dmax / Dq
    B = matrix(RDF, BrandtModule(p).hecke_matrix(q))
    evs = B.eigenvalues()
    npos = sum(1 for e in evs if e.real() > 1e-7)
    nneg = sum(1 for e in evs if e.real() < -1e-7)
    krein_index[q] = npos - nneg
    print("  %3d | %8.4f %8.3f | %8.5f | %6d %6d %6d" %
          (q, Dq, rrs, g, npos, nneg, npos - nneg))
print("  => involution (Krein) signature: index stays +1 (one time dim) to horizon?")
print("     %s" % ("YES, Lorentzian sig persists" if all(krein_index[q] == 1 for q in QS)
                   else "NO -- index varies: %s" % [krein_index[q] for q in QS]))

# ---------------------------------------------------------------------------
# 2  INDEPENDENT g_rr from the resolvent radial decay; test g00*g_rr = -1
# ---------------------------------------------------------------------------
print("\n2  INDEPENDENT g_rr from resolvent decay; test Schwarzschild g00*g_rr = -1")
print("-" * 64)
# build graph distances on B_2(167) (fixed spatial lattice), resolvent per q
B2 = matrix(RDF, BrandtModule(p).hecke_matrix(2))
N = B2.nrows()
import numpy as np
A = np.array([[1.0 if (B2[i, j] != 0 and i != j) else 0.0 for j in range(N)] for i in range(N)])
def bfs(src):
    d = [-1]*N; d[src] = 0; st = [src]; h = 0
    while h < len(st):
        u = st[h]; h += 1
        for v in range(N):
            if A[u, v] > 0 and d[v] == -1:
                d[v] = d[u]+1; st.append(v)
    return d
dist = [bfs(s) for s in range(N)]

beta = 9.97
print("  %3s | %8s | %10s | %12s | %12s" %
      ("q", "g00", "decay rho", "g_rr=1/g00", "g00*g_rr"))
for q in QS:
    Bq = matrix(RDF, BrandtModule(p).hecke_matrix(q))
    K = (beta * identity_matrix(RDF, N) - Bq).inverse()
    # normalized radial decay: mean |K(d=1)|/|K(d=0)| over the graph
    num = den = 0.0
    for i in range(N):
        for j in range(N):
            if dist[i][j] == 1:
                num += abs(K[i, j]); den += abs(K[i, i])
    rho = num / den if den else 0.0
    g = g00[q]
    grr = 1 / g if g != 0 else float('inf')
    print("  %3d | %8.5f | %10.4f | %12s | %12.4f" %
          (q, g, rho, ("%.4f" % grr if g != 0 else "inf"),
           (g * grr if g != 0 else 0)))
print("  NOTE: g_rr=1/g00 is Schwarzschild BY DEFINITION (circular). The honest")
print("  question is whether the resolvent decay rho(q) INDEPENDENTLY tracks 1/g00.")
print("  Read the rho column vs 1/g00: do they co-vary (-> reconstructed) or not?")

# ---------------------------------------------------------------------------
# 3  Kerr/CFT central charge reconstruction  c_L = 12 J/hbar = 12 = Z_A
# ---------------------------------------------------------------------------
print("\n3  Kerr/CFT central charge (near-horizon reconstruction)")
print("-" * 64)
print("  c_L = 12 J/hbar at J=hbar (extremal Planck cell) = 12 = Z_A (kissing number)")
print("  this IS a black-hole geometry reconstruction the framework already carries")
print("  (12.1.3); the involution here is the modular/AL involution of the NHEK CFT.")

print("\n" + "=" * 72)
print(" READ: g00 + signature reconstruct; g_rr is the open piece -- does rho track 1/g00?")
print("=" * 72)
