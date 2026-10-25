"""
116_minimizer_transform_zero_structure.sage — 2026-07-02

Zero structure of the transform of the x = 5 even-sector minimizer.
Machinery identical to 112 (zeta mode, 6 even sine modes, dps 30; the 112 build
reproduced the certified qmin to 1e-13). Computes:
  A. bottom eigenvector c of M(zeta, x=5); qmin (gate vs certified).
  B. G_c(tau) = sum_i c_i Ghat_i(tau) closed form; roots of G_c on [1, 34]
     (scan step 0.01 + bisection).
  C. at gamma_1 = 14.13472514, gamma_2 = 21.02203964: G_c, G_c', nearest root
     r0, |G_c'(r0)|, root count in [gamma-0.4, gamma+0.4].
  D. normalized slopes eta = |G'(root)| / (S_typ * L/2), S_typ = max |G_c| on
     [1, 34], tabulated for ALL roots (gamma-adjacent and control).

Output: _out/116_minimizer_transform_zero_structure.json
"""

import json, os
from mpmath import mp, mpf, pi as mpi, log as mlog, exp as mexp, \
    sqrt as msqrt, sin as msin, cos as mcos

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 116, "date": "2026-07-02", "checks": {}}

KS = [1, 3, 5, 7, 9, 11]
NM = len(KS)
mp.dps = 30
EULER = mp.euler
G1 = mpf("14.134725141734693790457251983562")
G2 = mpf("21.022039638771554992628479593897")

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
idx = min(range(NM), key=lambda i: E[i])
qmin = E[idx]
c = [Q[r, idx] for r in range(NM)]
receipt["checks"]["A_minimizer"] = {
    "qmin": mp.nstr(qmin, 12), "certified": "4.805644784236e-13",
    "c": [mp.nstr(v, 12) for v in c],
    "pole_alignment": mp.nstr(abs(mp.fsum([c[i] * mvec[i] for i in range(NM)])) /
                              msqrt(mp.fsum([v ** 2 for v in mvec])), 8)}
print("A qmin =", mp.nstr(qmin, 10), " (certified 4.8056e-13)")

def Ghat(a, k, tau):
    sgn = (-1) ** ((k - 1) // 2)
    if abs(a - tau) < mpf("1e-15"):
        t1 = L / 2
    else:
        t1 = msin((a - tau) * L / 2) / (a - tau)
    t2 = msin((a + tau) * L / 2) / (a + tau)
    return sgn * msqrt(2 / L) * (t1 + t2)

def Gc(tau):
    return mp.fsum([c[i] * Ghat(avals[i], KS[i], tau) for i in range(NM)])

# ---- B: roots on [1, 34] ----
step = mpf("0.01")
t = mpf(1)
prev = Gc(t)
roots = []
Styp = abs(prev)
while t < 34:
    t2 = t + step
    v2 = Gc(t2)
    Styp = max(Styp, abs(v2))
    if prev * v2 < 0:
        a, b, fa = t, t2, prev
        for _ in range(80):
            mid = (a + b) / 2
            fm = Gc(mid)
            if fa * fm <= 0:
                b = mid
            else:
                a, fa = mid, fm
        roots.append((a + b) / 2)
    t, prev = t2, v2
receipt["checks"]["B_roots"] = {"n_roots": len(roots),
    "roots": [mp.nstr(r, 12) for r in roots], "S_typ": mp.nstr(Styp, 8)}
print("B roots (%d):" % len(roots), [mp.nstr(r, 8) for r in roots])

# ---- C/D: slopes at every root; gamma diagnostics ----
scale = Styp * L / 2
rows = []
for r in roots:
    d1 = mp.diff(Gc, r)
    d2 = mp.diff(Gc, r, 2)
    near_g = min(abs(r - G1), abs(r - G2))
    rows.append({"root": mp.nstr(r, 12), "Gprime": mp.nstr(d1, 8),
                 "eta_norm_slope": mp.nstr(abs(d1) / scale, 6),
                 "G2nd": mp.nstr(d2, 6),
                 "dist_to_nearest_gamma": mp.nstr(near_g, 6)})
receipt["checks"]["D_root_slopes"] = rows
for row in rows:
    print("D root %-14s eta = %-12s dist_gamma = %s"
          % (row["root"], row["eta_norm_slope"], row["dist_to_nearest_gamma"]))

for name, g in [("gamma1", G1), ("gamma2", G2)]:
    v = Gc(g)
    d1 = mp.diff(Gc, g)
    nearby = [r for r in roots if abs(r - g) < mpf("0.4")]
    nearest = min(roots, key=lambda r: abs(r - g)) if roots else None
    receipt["checks"]["C_" + name] = {
        "G_at_gamma": mp.nstr(v, 8), "Gprime_at_gamma": mp.nstr(d1, 8),
        "eta_at_gamma": mp.nstr(abs(d1) / scale, 6),
        "n_roots_within_0.4": len(nearby),
        "nearest_root": mp.nstr(nearest, 12) if nearest is not None else "none",
        "dist_nearest_root": mp.nstr(abs(nearest - g), 6) if nearest is not None else "none"}
    print("C %-6s G = %-12s G' = %-12s roots within 0.4: %d, nearest %s"
          % (name, mp.nstr(v, 6), mp.nstr(d1, 6), len(nearby),
             receipt["checks"]["C_" + name]["nearest_root"]))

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

path = os.path.join(OUT, "116_minimizer_transform_zero_structure.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path)
