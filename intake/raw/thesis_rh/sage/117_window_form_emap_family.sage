"""
117_window_form_emap_family.sage — 2026-07-02

The certified x = 5 even-sector form expressed in the E-map family.
E-map function from script 74: h(v) = (pi/2) v^2 (2 pi v^2 - 3) e^{-pi v^2}
(int h = 0), k(u) = u^{1/2} sum_{n>=1} h(nu), g_k(w) = k(e^w).
Family: even parts of w-translates f_j(w) = [g_k(w - s_j) + g_k(w + s_j)]/2,
s_j in {0, 0.25, 0.5, 0.75}, restricted to [-L/2, L/2], L = log 5.
Computes (dps 30, machinery identical to 112/116):
  A. projections d^(j) onto the 6 even sine modes; Gram of the family;
     orthonormalization (Gram-Schmidt).
  B. K_ab = e^(a)^T M e^(b) in the orthonormal family; diag vs off-diag;
     SVD of the off-diagonal part (rank structure).
  C. bottom eigenvector of K mapped to mode space: overlap with the pole leg
     m_hat and with the full minimizer c.
  D. principal angle between span(family) and the bottom-2 eigenspace of M.

Output: _out/117_window_form_emap_family.json
"""

import json, os
from mpmath import mp, mpf, pi as mpi, log as mlog, exp as mexp, \
    sqrt as msqrt, sin as msin, cos as mcos

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 117, "date": "2026-07-02", "checks": {}}

KS = [1, 3, 5, 7, 9, 11]
NM = len(KS)
mp.dps = 30
EULER = mp.euler

def corr_entry(ai, aj, u, L):
    if u >= L:
        return mpf(0)
    M = L - u
    if ai == aj:
        return (M * mcos(ai * u) + msin(ai * u) / ai) / L
    t1 = (msin(aj * u) - msin(ai * u)) / (ai - aj)
    t2 = (msin(ai * u) + msin(aj * u)) / (ai + aj)
    return (t1 + t2) / L

def build_M_zeta(x):
    L = mlog(x)
    avals = [k * mpi / L for k in KS]
    m = []
    for a in avals:
        f = lambda w: msqrt(2 / L) * msin(a * (w + L / 2)) * mexp(-w / 2)
        m.append(mp.quad(f, [-L / 2, L / 2]))
    M = mp.zeros(NM, NM)
    const = -EULER - mlog(mpi)
    tail = -mlog(1 - mexp(-2 * L))
    for i in range(NM):
        for j in range(i, NM):
            d0 = mpf(1) if i == j else mpf(0)
            fint = (lambda ai, aj, dd: (lambda u:
                    (mexp(-2 * u) * dd - mexp(-u / 2) * corr_entry(ai, aj, u, L)) /
                    (1 - mexp(-2 * u))))(avals[i], avals[j], d0)
            arch = const * d0 + 2 * mp.quad(fint, [0, L]) + d0 * tail
            comb = mpf(0)
            for p in prime_range(2, x + 1):
                e = 1
                while p ** e <= x:
                    n = p ** e
                    comb += 2 * mlog(p) / msqrt(n) * corr_entry(avals[i], avals[j], mlog(n), L)
                    e += 1
            M[i, j] = 2 * m[i] * m[j] + arch - comb
            M[j, i] = M[i, j]
    return M, m, L, avals

X = 5
M, mvec, L, avals = build_M_zeta(X)
E, Q = mp.eigsy(M)
order = sorted(range(NM), key=lambda i: E[i])
cmin = [Q[r, order[0]] for r in range(NM)]

def h_fn(v):
    return (mpi / 2) * v * v * (2 * mpi * v * v - 3) * mexp(-mpi * v * v)

def g_k(w):
    u = mexp(w)
    tot = mpf(0)
    n = 1
    while True:
        t = h_fn(n * u)
        tot += t
        if abs(t) < mpf("1e-40") and n * u > 6:
            break
        n += 1
        if n > 4000:
            break
    return msqrt(u) * tot

SHIFTS = [mpf(0), mpf("0.25"), mpf("0.5"), mpf("0.75")]
NF = len(SHIFTS)

def f_j(w, s):
    return (g_k(w - s) + g_k(w + s)) / 2

# A: projections onto the sine modes
D = []
for s in SHIFTS:
    dj = []
    for i in range(NM):
        a, k = avals[i], KS[i]
        integ = lambda w: f_j(w, s) * msqrt(2 / L) * msin(a * (w + L / 2))
        dj.append(mp.quad(integ, [-L / 2, L / 2]))
    D.append(dj)
gram = [[mp.fsum([D[a][i] * D[b][i] for i in range(NM)]) for b in range(NF)]
        for a in range(NF)]
receipt["checks"]["A_projections"] = {
    "d_vectors": [[mp.nstr(v, 10) for v in dj] for dj in D],
    "family_gram_diag": [mp.nstr(gram[a][a], 8) for a in range(NF)]}
print("A family norms^2:", [mp.nstr(gram[a][a], 6) for a in range(NF)])

# Gram-Schmidt in mode space
Evecs = []
for a in range(NF):
    v = list(D[a])
    for e in Evecs:
        pr = mp.fsum([v[i] * e[i] for i in range(NM)])
        v = [v[i] - pr * e[i] for i in range(NM)]
    nv = msqrt(mp.fsum([x ** 2 for x in v]))
    if nv > mpf("1e-12"):
        Evecs.append([x / nv for x in v])
NE = len(Evecs)
print("A orthonormal family dimension:", NE)

def quad_form(u, v):
    return mp.fsum([u[i] * M[i, j] * v[j] for i in range(NM) for j in range(NM)])

K = [[quad_form(Evecs[a], Evecs[b]) for b in range(NE)] for a in range(NE)]
diag = [K[a][a] for a in range(NE)]
off = [[K[a][b] if a != b else mpf(0) for b in range(NE)] for a in range(NE)]
off_norm = msqrt(mp.fsum([off[a][b] ** 2 for a in range(NE) for b in range(NE)]))
diag_norm = msqrt(mp.fsum([d ** 2 for d in diag]))
Kmat = mp.matrix(K)
EK, QK = mp.eigsy(Kmat)
ordK = sorted(range(NE), key=lambda i: EK[i])
receipt["checks"]["B_K_in_family"] = {
    "K": [[mp.nstr(K[a][b], 8) for b in range(NE)] for a in range(NE)],
    "diag": [mp.nstr(d, 8) for d in diag],
    "offdiag_over_diag_norm": mp.nstr(off_norm / diag_norm, 6),
    "K_eigs": [mp.nstr(EK[ordK[i]], 8) for i in range(NE)]}
print("B K diag:", [mp.nstr(d, 6) for d in diag])
print("B ||offdiag||/||diag|| =", mp.nstr(off_norm / diag_norm, 6))
print("B K eigs:", [mp.nstr(EK[ordK[i]], 6) for i in range(NE)])

# C: bottom eigenvector of K in mode space; overlaps
bk = [QK[r, ordK[0]] for r in range(NE)]
vmode = [mp.fsum([bk[a] * Evecs[a][i] for a in range(NE)]) for i in range(NM)]
vn = msqrt(mp.fsum([x ** 2 for x in vmode]))
vmode = [x / vn for x in vmode]
mn = msqrt(mp.fsum([x ** 2 for x in mvec]))
ov_pole = abs(mp.fsum([vmode[i] * mvec[i] for i in range(NM)])) / mn
ov_min = abs(mp.fsum([vmode[i] * cmin[i] for i in range(NM)]))
receipt["checks"]["C_bottom_direction"] = {
    "K_bottom_eig": mp.nstr(EK[ordK[0]], 8),
    "overlap_with_pole_leg": mp.nstr(ov_pole, 8),
    "overlap_with_full_minimizer": mp.nstr(ov_min, 8)}
print("C K-bottom eig %s; overlap pole %s; overlap minimizer %s"
      % (mp.nstr(EK[ordK[0]], 6), mp.nstr(ov_pole, 6), mp.nstr(ov_min, 6)))

# D: principal angles between span(family) and bottom-2 eigenspace of M
V2 = [[Q[r, order[0]] for r in range(NM)], [Q[r, order[1]] for r in range(NM)]]
proj_sq = []
for v in V2:
    p2 = mp.fsum([mp.fsum([v[i] * Evecs[a][i] for i in range(NM)]) ** 2
                  for a in range(NE)])
    proj_sq.append(p2)
receipt["checks"]["D_radical_capture"] = {
    "bottom_vec_captured_fraction": mp.nstr(proj_sq[0], 8),
    "second_vec_captured_fraction": mp.nstr(proj_sq[1], 8)}
print("D near-radical capture: bottom %s, second %s"
      % (mp.nstr(proj_sq[0], 6), mp.nstr(proj_sq[1], 6)))

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, float):
        return o
    return o if isinstance(o, (str, int)) else str(o)

path = os.path.join(OUT, "117_window_form_emap_family.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path)
