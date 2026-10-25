#!/usr/bin/env sage
# =============================================================================
# 090d (Tom's registered additions D-1/D-2, run post-table from the
# CACHED matrices): the symbol check + participation ratios.
# D-1: s(n) = QW[n,n] (the truncation-basis diagonal) and the
#   even-sector diagonal — min vs mu_lambda = -1.30737656119: EQUAL =>
#   symbol-dominated edge; NOT EQUAL => the minimum is built by
#   off-diagonal mixing (under the post-table tunneling reading, the
#   mixing depth = the binding).
# D-2: participation ratios (1/sum v^4, normalized; never eigenvector
#   IDENTITIES — the registered class) of the bottom-cluster sector
#   eigenvectors vs N at lambda^2 = 13: localized (N-stable PR) =
#   bound states (tunneling reading); spreading ~ dim = edge.
# =============================================================================
from mpmath import mp, mpf, matrix as mpmatrix, eigsy, nstr, sqrt
import json, os, functools
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.dps = 120

print("="*74)
print("090d: D-1 symbol check + D-2 participation ratios (cached builds)")
print("="*74)

rows = json.load(open(os.path.join(OUT, "090_QW_l13_N40_dps120.json")))
d = len(rows)
QW = mpmatrix(int(d), int(d))
for i in range(d):
    for j in range(d):
        QW[i, j] = mpf(rows[i][j])
N40 = (d - 1)//2
MU = mpf("-1.30737656119")

print("\n[D-1] the symbol (diagonal) vs mu_lambda at lambda^2 = 13:")
diag = [QW[i, i] for i in range(d)]
mind = min(diag); imin = min(range(d), key=lambda i: diag[i])
print("   min_n QW[n,n] = %s at n = %+d   (mu = %s)"
      % (nstr(mind, 12), imin - N40, nstr(MU, 12)))
# even-sector diagonal: <e_k^+, QW e_k^+> = (QW[N+k,N+k] + QW[N-k,N-k])/2
#   + QW[N+k, N-k] (k >= 1); k = 0: QW[N,N]
evd = [QW[N40, N40]]
for k in range(1, N40+1):
    evd.append((QW[N40+k, N40+k] + QW[N40-k, N40-k])/2 + QW[N40+k, N40-k])
mine = min(evd); kmin = min(range(len(evd)), key=lambda k: evd[k])
print("   min_k even-sector diagonal = %s at k = %d"
      % (nstr(mine, 12), kmin))
print("   VERDICT D-1: symbol min %s mu (gap %s) => %s"
      % ("=" if abs(mind - MU) < mpf("1e-9") else "!=",
         nstr(mind - MU, 6),
         "SYMBOL-DOMINATED edge" if abs(mind - MU) < mpf("1e-9")
         else "the minimum is MIXING-BUILT (binding below the symbol"
              " floor — the bound-state/tunneling reading's signature)"))

print("\n[D-2] participation ratios of the bottom sector eigenvectors:")
def parity_blocks(QWm, N):
    N = int(N); dim = int(2*N + 1); r2 = mpf(1)/sqrt(mpf(2))
    Cp = mpmatrix(dim, int(N+1)); Cp[N, 0] = mpf(1)
    for k in range(1, N+1):
        Cp[N+k, k] = r2; Cp[N-k, k] = r2
    Cm = mpmatrix(dim, N)
    for k in range(1, N+1):
        Cm[N+k, k-1] = r2; Cm[N-k, k-1] = -r2
    return Cp.T*QWm*Cp, Cm.T*QWm*Cm
def sub_block(QWm, Nbig, N):
    off = int(Nbig - N); dd = int(2*N + 1)
    M = mpmatrix(dd, dd)
    for i in range(dd):
        for j in range(dd):
            M[i, j] = QWm[off+i, off+j]
    return M
PR = {}
for N in (16, 24, 32, 40):
    B = sub_block(QW, 40, N)
    Bp, _ = parity_blocks(B, N)
    E, V = eigsy(Bp)
    k0 = min(range(Bp.rows), key=lambda k: E[k])
    ks = sorted(range(Bp.rows), key=lambda k: E[k])[:3]
    prs = []
    for k in ks:
        v = [V[i, k] for i in range(Bp.rows)]
        s2 = sum(x*x for x in v); s4 = sum(x**4 for x in v)
        prs.append(float((s2*s2)/s4))
    PR[int(N)] = prs
    print("   N=%2d (dim %2d): PR of bottom 3 even modes = %s"
          % (N, N+1, ["%.2f" % p for p in prs]))
print("   VERDICT D-2: N-stable PR = LOCALIZED bound states (tunneling"
      " reading); PR ~ dim growth = delocalized edge.")
json.dump(dict(symbol_min=float(mind), mu=float(MU),
               even_diag_min=float(mine), PR=PR),
          open(os.path.join(OUT, "090d_symbol_pr.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/090d_symbol_pr.json]")
