"""
210: the [111] axial squeeze of the twelve-neighbour cage; the A_2 hexagon of
plaquettes; the reflection involution and its rate.

Computes, 2026-09-11:
  (a) the 12 FCC nearest neighbours split by the [111] zone axis (3 / 6 / 3),
      and which six are the oriented {110} reciprocal normals of receipt 197/209.
  (b) squeeze-invariance of the six equatorial plaquettes; regularity of their
      hexagon (edge lengths, adjacent angles).
  (c) the s -> 0 limit of the out-of-plane six: radius ratio and rotation angle
      against the equatorial hexagon.
  (d) Ollivier-Ricci curvature of the cage graph along the squeeze,
      kappa(u,v) = 1 - W_1(mu_u, mu_v) (convention of 11_qm/07), with the
      nearest-neighbour edge set recomputed at every step; constancy spread
      max(kappa) - min(kappa) per step.
  (e) the involution s -> -s (reflection in the (111) plane): involutivity,
      fixed locus, and the configuration match between s and -s.
  (f) rates at the fixed locus: the flowStep factor (1 - dt*kappa) of
      ClassicalRH/RicciFlow.lean against log 3, log phi, and kappa*.

Stands on: ClassicalRH/Confluence/WedgeIdentity.lean (wedge_identity),
ClassicalRH/RicciFlow.lean (flowStep, flowStep_contracts),
RiemannHypothesis/RicciClip.lean (flowIter_rate_gap, B167R_mulVec_ones),
RiemannHypothesis/PhotonFlow.lean (flowOp_tendsto_photonProj),
receipts 04/197, 04/209, 04/184, 11_qm/07.

Outputs: _out/210_axial_111_squeeze_hexagon_involution.json (appended rows)
"""

import json, os, itertools
import numpy as np
from scipy.optimize import linprog

OUT = "_out/210_axial_111_squeeze_hexagon_involution.json"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def row(d):
    fh.write(json.dumps(d) + "\n"); fh.flush()

phi = (1 + sqrt(5)) / 2
axis = vector(QQ, (1, 1, 1))

# ------------------------------------------------------------------ (a) split
shell = []
for p in itertools.product([-1, 0, 1], repeat=3):
    v = vector(QQ, p)
    if v.dot_product(v) == 2:
        shell.append(v)
print("(a) 12 FCC nearest neighbours, split by the [111] zone axis")
print("    |shell| =", len(shell))
groups = {}
for v in shell:
    d = int(v.dot_product(axis))
    groups.setdefault(d, []).append(v)
for d in sorted(groups, reverse=True):
    print("    p.[111] = %+d : %d vectors  %s" % (d, len(groups[d]),
          [tuple(x) for x in groups[d]]))
    row({"part": "a", "dot_111": d, "count": len(groups[d]),
         "vectors": [[int(y) for y in x] for x in groups[d]]})
equator = groups[0]
split = tuple(len(groups[d]) for d in sorted(groups, reverse=True))
print("    split =", split)
row({"part": "a_summary", "split": [int(x) for x in split],
     "is_3_6_3": bool(split == (3, 6, 3))})

# receipt 197/209 normals
normals = set()
for h in [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]:
    normals.add(h); normals.add(tuple(-vector(ZZ, h)))
eq_set = set(tuple(v) for v in equator)
print("    equatorial six == receipt 197 oriented normals:", eq_set == normals)
row({"part": "a_summary", "equator_equals_197_normals": bool(eq_set == normals)})

# ------------------------------------------------- (b) hexagon, squeeze-invariance
nhat = vector(QQ, (1, 1, 1)) / 3          # n / (n.n) so that squeeze is rational
def squeeze(v, s):
    par = v.dot_product(axis) * nhat
    return (v - par) + s * par

print("\n(b) the six equatorial plaquettes under the squeeze")
inv = all(squeeze(v, QQ(1)/3) == v and squeeze(v, QQ(7)) == v for v in equator)
print("    squeeze-invariant (p.[111] = 0):", inv)
ang = []
eq_sorted = list(equator)
for a, b in itertools.combinations(eq_sorted, 2):
    c = a.dot_product(b)
    if c == 1:
        ang.append(60)
    elif c == -1:
        ang.append(120)
    elif c == -2:
        ang.append(180)
norms = sorted(set(int(v.dot_product(v)) for v in equator))
print("    norms^2 =", norms, "  adjacent-pair angles present:", sorted(set(ang)))
print("    #pairs at 60 deg =", ang.count(60), " at 120 =", ang.count(120),
      " antipodal =", ang.count(180))
row({"part": "b", "squeeze_invariant": bool(inv), "norms2": norms,
     "n60": ang.count(60), "n120": ang.count(120), "n180": ang.count(180)})

# ------------------------------------------------ (c) the s=0 limit of the other six
print("\n(c) the out-of-plane six projected to the (111) plane (s = 0)")
proj = [squeeze(v, QQ(0)) for v in shell if v.dot_product(axis) != 0]
r_out2 = QQ(2)
r_in2 = proj[0].dot_product(proj[0])
print("    outer hexagon radius^2 =", r_out2, "  inner radius^2 =", r_in2)
print("    radius ratio^2 =", r_out2 / r_in2, " -> ratio =", sqrt(r_out2 / r_in2))
e0 = eq_sorted[0]
best = None
for p in proj:
    cosang = (e0.dot_product(p)) / sqrt(e0.dot_product(e0) * p.dot_product(p))
    a = arccos(cosang) * 180 / pi
    if best is None or abs(a) < abs(best):
        best = a
print("    minimal angle between the two hexagons =", RR(best).str(digits=12), "deg")
print("    distinct inner directions:", len(set(tuple(p / sqrt(p.dot_product(p))) for p in proj)))
row({"part": "c", "outer_r2": str(r_out2), "inner_r2": str(r_in2),
     "ratio2": str(r_out2 / r_in2), "ratio": RR(sqrt(r_out2 / r_in2)).str(digits=15),
     "min_angle_deg": RR(best).str(digits=12), "n_inner_dirs": len(proj)})

# --------------------------------------------- (d) Ollivier curvature along squeeze
def w1(mu, nu, D):
    n = len(mu)
    c = D.flatten()
    Aeq, beq = [], []
    for i in range(n):
        r = np.zeros(n * n); r[i * n:(i + 1) * n] = 1
        Aeq.append(r); beq.append(mu[i])
    for j in range(n):
        r = np.zeros(n * n); r[j::n] = 1
        Aeq.append(r); beq.append(nu[j])
    res = linprog(c, A_eq=np.array(Aeq), b_eq=np.array(beq),
                  bounds=[(0, None)] * (n * n), method="highs")
    return float(res.fun) if res.success else None

def cage(s):
    pts = [vector(QQ, (0, 0, 0))] + [squeeze(v, s) for v in shell]
    n = len(pts)
    d2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            w = pts[i] - pts[j]
            d2[(i, j)] = w.dot_product(w)
    shell_d2 = [d2[(i, j)] for i in range(1, n) for j in range(i + 1, n)]
    mn = min(shell_d2)
    E = [(0, k) for k in range(1, n)]
    E += [(i, j) for i in range(1, n) for j in range(i + 1, n) if d2[(i, j)] == mn]
    return n, E, mn

print("\n(d) Ollivier curvature along the [111] squeeze")
print("    %-8s %-6s %-10s %-12s %-12s %-12s %-12s" %
      ("s", "|E|", "min d2", "kappa_min", "kappa_max", "spread", "kappa_mean"))
grid = [QQ(1), QQ(9)/10, QQ(3)/4, QQ(1)/2, QQ(1)/3, QQ(1)/4, QQ(1)/10, QQ(0)]
for s in grid:
    n, E, mn = cage(s)
    G = Graph([list(range(n)), E], format='vertices_and_edges')
    if not G.is_connected():
        row({"part": "d", "s": str(s), "connected": False}); continue
    Dm = np.array([[float(G.distance(i, j)) for j in range(n)] for i in range(n)])
    ks = []
    for (u, v) in E:
        Nu, Nv = G.neighbors(u), G.neighbors(v)
        mu = np.zeros(n); nu = np.zeros(n)
        for x in Nu: mu[x] = 1.0 / len(Nu)
        for x in Nv: nu[x] = 1.0 / len(Nv)
        W = w1(mu, nu, Dm)
        if W is not None:
            ks.append(1.0 - W / float(G.distance(u, v)))
    kmin, kmax, kmean = min(ks), max(ks), sum(ks) / len(ks)
    print("    %-8s %-6d %-10s %-12s %-12s %-12s %-12s" %
          (str(s), len(E), str(mn), RR(kmin).str(digits=9), RR(kmax).str(digits=9),
           RR(kmax - kmin).str(digits=9), RR(kmean).str(digits=9)))
    row({"part": "d", "s": str(s), "nE": len(E), "min_d2": str(mn),
         "kappa_min": RR(kmin).str(digits=15), "kappa_max": RR(kmax).str(digits=15),
         "spread": RR(kmax - kmin).str(digits=15),
         "kappa_mean": RR(kmean).str(digits=15), "connected": True})

# -------------------------------------------------------- (e) the involution s -> -s
print("\n(e) the reflection involution in the (111) plane")
refl = lambda v: v - 2 * v.dot_product(axis) * nhat
twice = all(refl(refl(v)) == v for v in shell)
maps_family = all(refl(squeeze(v, QQ(1)/2)) == squeeze(refl(v), QQ(1)/2) for v in shell)
sends_s = all(squeeze(refl(v), QQ(1)/2) == squeeze(v, -QQ(1)/2) for v in shell)
fixed = [tuple(v) for v in shell if refl(v) == v]
print("    refl o refl = id :", twice)
print("    commutes with the squeeze :", maps_family)
print("    refl(p)(s) == p(-s) :", sends_s)
print("    pointwise fixed shell vectors :", len(fixed), "=", fixed)
row({"part": "e", "involutive": bool(twice), "commutes": bool(maps_family),
     "sends_s_to_minus_s": bool(sends_s), "n_fixed_shell": len(fixed),
     "fixed": [[int(y) for y in v] for v in fixed]})

# ------------------------------------------------------------------ (f) the rate
print("\n(f) rate at the fixed locus s = 0")
n, E, mn = cage(QQ(0))
G = Graph([list(range(n)), E], format='vertices_and_edges')
Dm = np.array([[float(G.distance(i, j)) for j in range(n)] for i in range(n)])
ks = []
for (u, v) in E:
    Nu, Nv = G.neighbors(u), G.neighbors(v)
    mu = np.zeros(n); nu = np.zeros(n)
    for x in Nu: mu[x] = 1.0 / len(Nu)
    for x in Nv: nu[x] = 1.0 / len(Nv)
    W = w1(mu, nu, Dm)
    if W is not None:
        ks.append(1.0 - W / float(G.distance(u, v)))
kbar = sum(ks) / len(ks)
KSTAR = float(-0.2176131078)
print("    kappa_mean(s=0) =", RR(kbar).str(digits=15))
print("    log 3  =", RR(log(3)).str(digits=15))
print("    log phi =", RR(log(phi)).str(digits=15))
print("    kappa*  =", KSTAR)
for dt in [QQ(1)/10, QQ(1)/4, QQ(1)/2, QQ(1)]:
    f = 1 - float(dt) * kbar
    print("    dt=%-5s flowStep factor 1-dt*kappa = %-18s |.|<1 : %s"
          % (str(dt), RR(f).str(digits=12), abs(f) < 1))
    row({"part": "f", "dt": str(dt), "factor": RR(f).str(digits=15),
         "contracts": bool(abs(f) < 1)})
row({"part": "f_summary", "kappa_mean_s0": RR(kbar).str(digits=15),
     "log3": RR(log(3)).str(digits=15), "logphi": RR(log(phi)).str(digits=15),
     "kappa_star": float(KSTAR)})

fh.close()
print("\nwrote", OUT)
