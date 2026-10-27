# fl_rows.py -- the series used: eta-row dual (cached D_Sage row), I5 ideal-count series, photon-row dual, Q_infinity.
import numpy as np, math, json, os
from fl_core import DSeries
ROWS = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
FIX = {5003: 0, 20021: 2, 50021: 2}
HERE = os.path.dirname(os.path.abspath(__file__))

def eta_row(p):
    Z = np.load(ROWS % p); D = Z["D_f%d_r1" % FIX[p]]
    assert np.max(np.abs(D.imag)) == 0
    D = D.real.copy(); D[0] = 0
    N0 = int(np.nonzero(D)[0][0]); assert N0 == p // 108 + 1
    nz = np.nonzero(D)[0]
    return D, N0, DSeries(np.log(nz / N0), D[nz] / D[N0], "eta_%d" % p)

def photon_row(p):
    Z = np.load(ROWS % p); S0 = Z["cusp"][0].copy(); S0[0] = 0
    nz = np.nonzero(np.abs(S0) > 0)[0]; n1 = nz[0]
    return S0, n1, DSeries(np.log(nz / n1), S0[nz] / S0[n1], "photon_%d" % p)

_RK = None
def rK_table(M):
    """r_K(m) = sum_{d|m} chi_{-3}(d), m <= M (numpy sieve); exactness cross-checked against Sage in fl_rk_check.sage."""
    global _RK
    if _RK is not None and len(_RK) > M: return _RK
    chi = np.zeros(M + 1, np.int64); d = np.arange(1, M + 1); chi[1:] = np.where(d % 3 == 0, 0, np.where(d % 3 == 1, 1, -1))
    r = np.zeros(M + 1, np.int64)
    for dd in range(1, M + 1):
        if chi[dd]: r[dd::dd] += chi[dd]
    _RK = r; return r

def i5_series(p, kmax_rule="I5"):
    """P_D^{I5}: sum over N0 <= n, 108 n < 2p of 2 r_K(108 n - p) n^{-w}."""
    N0 = p // 108 + 1; ns = np.array([n for n in range(N0, 2 * p) if 108 * n < 2 * p])
    r = rK_table(2 * p); c = 2 * r[108 * ns - p]
    keep = c != 0; ns = ns[keep]; c = c[keep].astype(float)
    lead = ns[0]
    return dict(N0=N0, n=ns, c=c), DSeries(np.log(ns / lead), c / c[0], "I5_%d" % p)

def qinf_series(m0, K=1000):
    """Q_inf^{(m0)}(e^{-tau}) = sum_k r_K(m0 + 108 k) e^{-tau k} / r_K(m0), variable tau (lam_k = k)."""
    r = rK_table(m0 + 108 * K); ks = np.arange(K); c = r[m0 + 108 * ks].astype(float)
    keep = c != 0; ks = ks[keep]; c = c[keep]
    return DSeries(ks - ks[0], c / c[0], "Qinf_%d" % m0), ks[0]
