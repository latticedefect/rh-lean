# jitterbug (2026-12-14). Tom: "wick fold unfold?", then "Yes, build it".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_jitterbug/RUN.md):
#   QUESTION: (a) What is the spherical design strength of the twist family P(t) (cyclic shifts of (0, +-1, +-t))
#   along a fine grid of t in [0, 3], and at the exact golden twists t = phi^{-1}, phi? (b) What are the exact moments,
#   degree <= 6, of the cuboctahedron P(1) and the icosahedra P(phi^{-1}), P(phi), against the sphere? (c) Is the
#   rigid-triangle jitterbug similar to P(t): (c1) the symmetric screw jitterbug (the cuboctahedron's triangle turned
#   by theta about (1,1,1), slid to keep the hinge, reflected into the eight octants) against P(t) up to similarity;
#   (c2) the screw motions with no symmetry imposed (each of the 8 triangles turned about and slid along its own fixed
#   axis: 16 unknowns, 36 hinge equations): the dimension of the solution set along the family, and where random
#   starts land; (c3) the free hinged mechanism of 8 rigid triangles (no axes): its infinitesimal internal freedom.
#   HYPOTHESIS: (a) strength exactly 3 at every rational grid point (t = 0 included, as a multiset), exactly 5 at
#   t = phi^{+-1} in Q(sqrt 5), never 6; the degree-4 defect is a multiple of t^4 - 3t^2 + 1 and changes sign in
#   [0, 3] only at phi^{-1} and phi. (b) cuboctahedron: sum x^4 = 8, sum x^2y^2 = 4 against the sphere's 48/5, 16/5;
#   icosahedra: every monomial of degree <= 5 at the sphere's value. (c1) every symmetric screw state is P(t) up to
#   similarity to 1e-12, with cos(theta) = (1 + t)/(2 sqrt(t^2 - t + 1)). (c2) the Jacobian has rank 15 at every
#   sampled family point (the solution set is locally the one-parameter family). (c3) at least 2 internal degrees of
#   freedom (the free mechanism is not the jitterbug alone).
#   REFUTES: (a) a rational grid point with strength != 3, or strength != 5 at a golden twist; (c1) a deviation
#   > 1e-9; (c2) rank < 15 at a family point not at a special state (more screw motions than the family).
#   Stop (a Lean statement contradicted): the moments differ from RH.Jitterbug.mom_P; P(t) is not a 3-design at
#   some t; the 5-design locus is not t^4 - 3t^2 + 1 = 0; P(t) is a 6-design somewhere; the twist cosine differs
#   from RH.Jitterbug.twist_cos.
# Run: sage -python compute/sage/jitterbug/jitterbug_designs.py > compute/receipts/2026-12-14_jitterbug/log.txt
import time
import itertools

import numpy as np
from sage.all import QQ, ZZ, PolynomialRing, QuadraticField, factor, gcd, matrix, sqrt, Integer

T0 = time.time()
STOP = []


def dfact(n):
    """n!! with (-1)!! = 0!! = 1."""
    r = Integer(1)
    while n > 1:
        r *= n
        n -= 2
    return r


def sphere_moment(a, b, c):
    """Average of x^a y^b z^c over the unit sphere S^2 (the Lean sphereMoment)."""
    if a % 2 or b % 2 or c % 2:
        return QQ(0)
    return QQ(dfact(a - 1) * dfact(b - 1) * dfact(c - 1)) / dfact(a + b + c + 1)


def P(t):
    """The Lean list RH.Jitterbug.P t, same order."""
    return [(0, 1, t), (0, 1, -t), (0, -1, t), (0, -1, -t),
            (t, 0, 1), (-t, 0, 1), (t, 0, -1), (-t, 0, -1),
            (1, t, 0), (1, -t, 0), (-1, t, 0), (-1, -t, 0)]


def monomials(deg):
    return [(a, b, deg - a - b) for a in range(deg + 1) for b in range(deg + 1 - a)]


def mom(L, a, b, c):
    return sum(v[0] ** a * v[1] ** b * v[2] ** c for v in L)


def mom_P_closed(t, a, b, c):
    """RH.Jitterbug.mom_P."""
    z = lambda n: 1 if n == 0 else 0
    s = lambda n: 1 + (-1) ** n
    return s(b) * s(c) * z(a) * t ** c + s(a) * s(c) * z(b) * t ** a + s(a) * s(b) * z(c) * t ** b


def strength(L, maxdeg=7):
    """Largest s <= maxdeg such that L is a spherical s-design by moments (all points at one radius)."""
    rho = sum(x ** 2 for x in L[0])
    assert all(sum(x ** 2 for x in v) == rho for v in L)
    N = len(L)
    for d in range(1, maxdeg + 1):
        for (a, b, c) in monomials(d):
            if mom(L, a, b, c) != N * rho ** (d // 2) * sphere_moment(a, b, c):
                return d - 1
    return maxdeg


print("== (a) design strength of P(t) ==")
# symbolic defects over Q[t]
R = PolynomialRing(QQ, "t")
t = R.gen()
rho = 1 + t ** 2
deg_defects = {}
for d in range(1, 8):
    defs = []
    for (a, b, c) in monomials(d):
        m = mom(P(t), a, b, c)
        if m != mom_P_closed(t, a, b, c):
            STOP.append(("mom_P mismatch", (a, b, c)))
        defect = m - 12 * rho ** (d // 2) * sphere_moment(a, b, c)
        if defect != 0:
            defs.append(((a, b, c), defect))
    deg_defects[d] = defs
    print(f"degree {d}: {len(defs)} of {len(monomials(d))} monomials with nonzero defect over Q[t]")
    for (abc, df) in defs:
        print(f"   {abc}: defect = {df} = {factor(df)}")
g4 = gcd([df for (_, df) in deg_defects[4]])
print("gcd of the degree-4 defects:", factor(g4))
if g4.monic() != (t ** 4 - 3 * t ** 2 + 1):
    STOP.append(("degree-4 defect locus", g4))
g6 = gcd([df for (_, df) in deg_defects[6]] + [g4])
print("gcd of the degree-6 defects with the degree-4 locus:", g6, "(1 = no common root: never a 6-design)")
if g6.degree() > 0:
    STOP.append(("6-design somewhere", g6))
for d in (1, 2, 3, 5):
    if deg_defects[d]:
        STOP.append(("nonzero defect at degree", d))

# rational grid
GRID = [QQ(k) / 1000 for k in range(0, 3001)]
counts = {}
bad = []
for tt in GRID:
    s_ = strength(P(tt), 7)
    counts[s_] = counts.get(s_, 0) + 1
    if s_ != 3:
        bad.append((tt, s_))
print(f"rational grid t = k/1000, k = 0..3000 ({len(GRID)} points): strength counts {counts}")
print("grid points with strength != 3:", bad[:10])
D4 = 4 * (t ** 4 - 3 * t ** 2 + 1)  # sum x^4 - 3 sum x^2 y^2
assert mom(P(t), 4, 0, 0) - 3 * mom(P(t), 2, 2, 0) == D4
signs = [(tt, D4(tt)) for tt in GRID]
changes = [(signs[i][0], signs[i + 1][0]) for i in range(len(signs) - 1)
           if signs[i][1] * signs[i + 1][1] < 0 or signs[i][1] == 0]
print("sum x^4 - 3 sum x^2y^2 = 4(t^4 - 3t^2 + 1); sign changes on the grid between:",
      [(float(a), float(b)) for a, b in changes])
# exact golden twists
K = QuadraticField(5, "s5")
s5 = K.gen()
phi = (1 + s5) / 2
for name, tt in (("phi^-1", 1 / phi), ("phi", phi), ("1", K(1)), ("0", K(0))):
    print(f"t = {name}: strength (exact, Q(sqrt5), up to 7) = {strength(P(tt), 7)}")
gold_strength = (strength(P(1 / phi), 7), strength(P(phi), 7))
if gold_strength != (5, 5):
    STOP.append(("golden strength", gold_strength))
results_a = dict(grid_counts=counts, golden=gold_strength, changes=changes)

print()
print("== (b) exact moments, even monomials of degree <= 6 (others vanish) ==")
even_monos = [(a, b, c) for d in (2, 4, 6) for (a, b, c) in monomials(d) if a % 2 == 0 and b % 2 == 0 and c % 2 == 0]
for name, tt in (("cuboctahedron P(1)", K(1)), ("icosahedron P(phi^-1)", 1 / phi), ("icosahedron P(phi)", phi),
                 ("doubled octahedron P(0)", K(0))):
    L = P(tt)
    r = sum(x ** 2 for x in L[0])
    print(f"{name}: rho = |v|^2 = {r}")
    for (a, b, c) in even_monos:
        m = mom(L, a, b, c)
        sph = 12 * r ** ((a + b + c) // 2) * sphere_moment(a, b, c)
        print(f"   x^{a} y^{b} z^{c}: sum = {m}   sphere 12 rho^k <.> = {sph}   {'=' if m == sph else '!='}")

print()
print("== (c1) the symmetric screw jitterbug against P(t) ==")
n_hat = np.ones(3) / np.sqrt(3.0)


def rot(axis, th):
    axis = np.asarray(axis, float)
    axis = axis / np.linalg.norm(axis)
    K_ = np.array([[0, -axis[2], axis[1]], [axis[2], 0, -axis[0]], [-axis[1], axis[0], 0]])
    return np.eye(3) + np.sin(th) * K_ + (1 - np.cos(th)) * K_ @ K_


T0tri = np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], float)
g0 = T0tri.mean(axis=0)
SIGNS = [np.array(e, float) for e in itertools.product([1, -1], repeat=3)]


def sym_state(th):
    """Turn T0 about (1,1,1) by th, slide along (1,1,1) so vertex 0 lies on x0 = 0, reflect into the octants."""
    Rm = rot(np.ones(3), th)
    tri = g0 + (T0tri - g0) @ Rm.T
    tri = tri - tri[0, 0] * np.ones(3)          # slide along (1,1,1)
    pts = [np.diag(e) @ v for e in SIGNS for v in tri]
    return tri, pts


def dedupe(pts, tol=1e-9):
    out = []
    for p in pts:
        if all(np.linalg.norm(p - q) > tol for q in out):
            out.append(p)
    return out


def set_distance(A, B):
    return max(min(np.linalg.norm(a - b) for b in B) for a in A)


max_dev = 0.0
max_cos_err = 0.0
rows = []
for deg in np.arange(-180, 180.001, 2.5):
    th = np.radians(deg)
    tri, pts = sym_state(th)
    x, y = tri[0, 1], tri[0, 2]
    jn = x * x - x * y + y * y
    uniq = dedupe(pts)
    edge = [np.linalg.norm(tri[i] - tri[(i + 1) % 3]) for i in range(3)]
    if abs(x) > 1e-12:
        tt = abs(y) / abs(x)
        lam = abs(x)
        PT = [lam * np.array(v, float) for v in P(tt)]
        dev = max(set_distance(uniq, PT), set_distance(PT, uniq))
        tsigned = y / x
    else:
        tt, tsigned = 0.0, float("inf")
        PT = [np.array(v, float) for v in P(0.0)]
        dev = max(set_distance(uniq, PT), set_distance(PT, uniq))
    max_dev = max(max_dev, dev)
    if abs(deg) <= 60 and abs(x) > 1e-12:
        c_pred = (1 + tsigned) / (2 * np.sqrt(tsigned ** 2 - tsigned + 1))
        max_cos_err = max(max_cos_err, abs(np.cos(th) - c_pred))
    rows.append((deg, len(uniq), max(edge) - min(edge), jn, tsigned, tt, dev))
print(" theta(deg) #pts  edge spread   x^2-xy+y^2   t=y/x       |t|    dev from |x| P(|t|)")
for r_ in rows:
    if r_[0] % 15 == 0 or abs(abs(r_[0]) - 22.5) < 1e-9:
        print(f"  {r_[0]:7.1f}  {r_[1]:3d}  {r_[2]:.1e}   {r_[3]:.12f}  {r_[4]:+.6f}  {r_[5]:.6f}  {r_[6]:.1e}")
print(f"max deviation from P(t) up to similarity over all {len(rows)} angles: {max_dev:.2e}")
print(f"max |cos(theta) - (1+t)/(2 sqrt(t^2-t+1))| for |theta| <= 60 deg: {max_cos_err:.2e}")
if max_cos_err > 1e-9:
    STOP.append(("twist_cos", max_cos_err))
# where are the golden and named states
from scipy.optimize import brentq


def t_of(deg):
    tri, _ = sym_state(np.radians(deg))
    return tri[0, 2] / tri[0, 1]


phif = (1 + np.sqrt(5)) / 2
def angle_of(target):
    for side in (59.9, -59.9):
        f0, f1 = t_of(0.0) - target, t_of(side) - target
        if f0 * f1 < 0:
            return brentq(lambda d: t_of(d) - target, min(0.0, side), max(0.0, side))
    return float("nan")


th_g1 = angle_of(1 / phif)
th_g2 = angle_of(phif)
print(f"t = phi^-1 at theta = {th_g1:.6f} deg, t = phi at theta = {th_g2:.6f} deg; "
      f"cos^2 = {np.cos(np.radians(th_g1))**2:.12f}, (7+3 sqrt5)/16 = {(7 + 3 * np.sqrt(5)) / 16:.12f}")
neg = [r_[0] for r_ in rows if np.isfinite(r_[4]) and r_[4] < -1e-12]
pos = [r_[0] for r_ in rows if (not np.isfinite(r_[4])) or r_[4] >= -1e-12]
negp = [float(d) for d in neg if d > 0]
negm = [float(d) for d in neg if d < 0]
print(f"t < 0 (triangles cross the centre plane) on the grid exactly at theta in [{min(negm)}, {max(negm)}] and "
      f"[{min(negp)}, {max(negp)}] deg ({len(neg)} grid angles), i.e. 60 < |theta| < 120 deg")
print("t >= 0 for |theta| <= 60 deg (oct -> ico -> cuboct -> ico' -> oct); the family has period 180 deg in theta")
per = max(abs(rows[i][4] - rows[i + 72][4]) for i in range(len(rows) - 72)
          if np.isfinite(rows[i][4]) and np.isfinite(rows[i + 72][4]))
print(f"max |t(theta) - t(theta + 180 deg)| on the grid: {per:.1e}")

print()
print("== (c2) screw motions with no symmetry imposed ==")
# triangle of octant e: D_e T0 turned about its own axis n_e = e/sqrt3 by th_e and slid by s_e along n_e
TRI_E = [np.array([np.diag(e) @ v for v in T0tri]) for e in SIGNS]
AX_E = [e / np.sqrt(3.0) for e in SIGNS]
CEN_E = [tri.mean(axis=0) for tri in TRI_E]
idx = {tuple(e.astype(int)): i for i, e in enumerate(SIGNS)}
PAIRS = []
for i, e in enumerate(SIGNS):
    for k in range(3):
        f = e.copy()
        f[k] = -f[k]
        j = idx[tuple(f.astype(int))]
        if i < j:
            PAIRS.append((i, j, k))
assert len(PAIRS) == 12


def verts(p):
    out = []
    for i in range(8):
        th, s = p[2 * i], p[2 * i + 1]
        Rm = rot(AX_E[i], th)
        out.append(CEN_E[i] + (TRI_E[i] - CEN_E[i]) @ Rm.T + s * AX_E[i])
    return out


def resid(p):
    V = verts(p)
    return np.concatenate([V[i][k] - V[j][k] for (i, j, k) in PAIRS])


def family_point(deg):
    th = np.radians(deg)
    tri, _ = sym_state(th)
    slide = (tri.mean(axis=0) - g0)[0] * np.sqrt(3.0)     # slide along n = (1,1,1)/sqrt3
    p = []
    for e in SIGNS:
        p += [np.prod(e) * th, slide]
    return np.array(p)


def jac(p, h=1e-6):
    J = np.zeros((36, 16))
    for m in range(16):
        dp = np.zeros(16)
        dp[m] = h
        J[:, m] = (resid(p + dp) - resid(p - dp)) / (2 * h)
    return J


ranks = []
for deg in [-55, -45, -35, -22.5, -10, 5, 10, 22.24, 30, 40, 50, 55]:
    p = family_point(deg)
    r0 = np.max(np.abs(resid(p)))
    sv = np.linalg.svd(jac(p), compute_uv=False)
    rank = int(np.sum(sv > 1e-6 * sv[0]))
    ranks.append(rank)
    print(f"  theta = {deg:7.2f} deg: residual {r0:.1e}, Jacobian rank {rank} of 16, smallest singular values "
          f"{', '.join(f'{v:.2e}' for v in sv[-3:])}")
for deg in (0.0, 60.0):
    p = family_point(deg)
    sv = np.linalg.svd(jac(p), compute_uv=False)
    print(f"  special state theta = {deg} deg: residual {np.max(np.abs(resid(p))):.1e}, rank "
          f"{int(np.sum(sv > 1e-6 * sv[0]))}, smallest singular values {', '.join(f'{v:.2e}' for v in sv[-3:])}")
from scipy.optimize import least_squares

rng = np.random.default_rng(20261214)
landed = {"on family": 0, "off family": 0, "not converged": 0}
off_examples = []
for trial in range(200):
    p0 = family_point(rng.uniform(-60, 60)) + rng.normal(0, 0.3, 16)
    sol = least_squares(resid, p0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    if np.max(np.abs(sol.fun)) > 1e-10:
        landed["not converged"] += 1
        continue
    V = verts(sol.x)
    pts = dedupe([v for tri in V for v in tri])
    A = V[idx[(1, 1, 1)]]
    x, y = A[0, 1], A[0, 2]
    if len(pts) == 12 and abs(A[0, 0]) < 1e-9 and abs(x) > 1e-9:
        tt = abs(y / x)
        PT = [abs(x) * np.array(v, float) for v in P(tt)]
        dev = max(set_distance(pts, PT), set_distance(PT, pts))
    else:
        dev = np.inf
    if dev < 1e-8:
        landed["on family"] += 1
    else:
        landed["off family"] += 1
        if len(off_examples) < 3:
            off_examples.append((len(pts), dev, np.round(sol.x, 4)))
print(f"200 random starts (family point at a random angle + N(0, 0.3) on all 16 unknowns), least squares: {landed}")
for ex in off_examples:
    print("   off-family solution: #distinct vertices", ex[0], "deviation", ex[1], "params", ex[2])

print()
print("== (c3) the free hinged mechanism of 8 rigid triangles ==")
# infinitesimal motions: each triangle a rigid velocity (w_a, u_a); at a shared vertex p: w_a x p + u_a = w_b x p + u_b


def flex_count(tris, ring):
    rows_ = []
    for (i, j, k) in PAIRS:
        p_ = tris[i][k]
        for comp in range(3):
            row = [ring(0)] * 48
            # (w x p)_comp = sum_m eps(comp, m, n) w_m p_n
            for m in range(3):
                for nn in range(3):
                    eps = ((comp - m) * (m - nn) * (nn - comp)) / 2
                    if eps != 0:
                        row[6 * i + m] += ring(eps) * p_[nn]
                        row[6 * j + m] -= ring(eps) * p_[nn]
            row[6 * i + 3 + comp] += 1
            row[6 * j + 3 + comp] -= 1
            rows_.append(row)
    Mx = matrix(ring, rows_)
    r = Mx.rank()
    return r, 48 - r - 6


cub_tris = [[tuple(QQ(int(c)) for c in v) for v in tri] for tri in TRI_E]
r, dof = flex_count(cub_tris, QQ)
print(f"cuboctahedron: hinge equations 36, rank {r}, internal infinitesimal freedom 48 - {r} - 6 = {dof}")
ico_tris = []
tg = 1 / phi
for e in itertools.product([1, -1], repeat=3):
    ico_tris.append([(K(0), K(e[1]), K(e[2]) * tg), (K(e[0]) * tg, K(0), K(e[2])), (K(e[0]), K(e[1]) * tg, K(0))])
r2, dof2 = flex_count(ico_tris, K)
print(f"icosahedron P(phi^-1): rank {r2}, internal infinitesimal freedom {dof2}")
oct_tris = []
for e in itertools.product([1, -1], repeat=3):
    oct_tris.append([(QQ(0), QQ(e[1]), QQ(0)), (QQ(0), QQ(0), QQ(e[2])), (QQ(e[0]), QQ(0), QQ(0))])
r3, dof3 = flex_count(oct_tris, QQ)
print(f"octahedron P(0): rank {r3}, internal infinitesimal freedom {dof3}")

print()
print("STOP conditions hit:", STOP if STOP else "none")
print(f"wall time {time.time() - T0:.1f} s")
