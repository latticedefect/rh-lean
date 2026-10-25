"""
212: the dipole eigenvalue along the jitterbug, and the frustration gap.

Computes, 2026-09-11:
  (a) for the jitterbug family v(t) = {(+-1,+-t,0), (0,+-1,+-t), (+-t,0,+-1)},
      the nearest-neighbour graph at each t and whether sum_{w~v} w = c(t) * v
      holds for ALL 12 vertices (i.e. whether every linear functional is an
      adjacency eigenvector); c(t) is then the dipole eigenvalue.
  (b) c(t) at the named stages: octahedron t=0, small icosahedron t=1/phi,
      cuboctahedron t=1, icosahedron t=phi.
  (c) the frustration gap c(phi) - c(1), exactly, in Q(sqrt5).
  (d) that gap against the kernel's wedge constants:
      sqrt5 - 2 = 1/phi^3        (WedgeIdentity.sqrt5_sub_two_eq_inv_phi_cubed)
      1/3 - 1/(2 phi) = 1/(6 phi^4)  (WedgeIdentity.wedge_identity)
      phi^4 + phi^-4 = 7             (WedgeIdentity.phi_pow4_add_inv_pow4)
  (e) the full adjacency spectrum at t=1 and t=phi, with the linear triplet
      located in each.

Stands on: receipts 04/197, 04/209, 04/210, 04/211;
ClassicalRH/Confluence/WedgeIdentity.lean (wedge_identity, unit_obstruction,
sqrt5_sub_two_eq_inv_phi_cubed, phi_pow4_add_inv_pow4).

Outputs: _out/212_dipole_eigenvalue_across_the_jitterbug.json (appended rows)
"""

import json, os

OUT = "_out/212_dipole_eigenvalue_across_the_jitterbug.json"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(x):
    if isinstance(x, dict):  return {k: _san(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [_san(v) for v in x]
    if isinstance(x, bool): return x
    if isinstance(x, (int, float, str)) or x is None: return x
    try:
        if x in ZZ: return int(x)
    except Exception: pass
    return str(x)
def row(d):
    fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

K.<sq5> = QuadraticField(5)
phi = (1 + sq5) / 2

def verts(t):
    out = []
    for a in [1, -1]:
        for b in [1, -1]:
            out.append(vector(K, (a, b * t, 0)))
            out.append(vector(K, (0, a, b * t)))
            out.append(vector(K, (b * t, 0, a)))
    return out

def dipole_eigenvalue(t):
    V = verts(t)
    n = len(V)
    d2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            w = V[i] - V[j]
            d2[(i, j)] = w.dot_product(w)
    pos = [x for x in d2.values() if x != 0]
    if not pos:
        return None, None, None, None
    mn = min(pos, key=lambda z: RR(z))
    adj = {i: [] for i in range(n)}
    for (i, j), val in d2.items():
        if val == mn:
            adj[i].append(j); adj[j].append(i)
    degs = sorted(set(len(adj[i]) for i in range(n)))
    cs, ok = [], True
    for i in range(n):
        s = sum((V[j] for j in adj[i]), vector(K, (0, 0, 0)))
        # solve s = c * V[i] on a nonzero coordinate
        nz = [k for k in range(3) if V[i][k] != 0]
        c = s[nz[0]] / V[i][nz[0]]
        if s != c * V[i]:
            ok = False
        cs.append(c)
    same = all(c == cs[0] for c in cs)
    return (cs[0] if (ok and same) else None), ok and same, mn, degs

print("(a)(b) dipole eigenvalue c(t) along the jitterbug")
print("    %-22s %-14s %-12s %-10s %-22s" % ("stage", "t", "min d2", "degrees", "c(t)"))
stages = [("octahedron", K(0)), ("small icosahedron", 1 / phi),
          ("t = 1/2", K(1) / 2), ("cuboctahedron", K(1)),
          ("t = 3/2", K(3) / 2), ("icosahedron", phi)]
res = {}
for name, t in stages:
    c, ok, mn, degs = dipole_eigenvalue(t)
    res[name] = c
    print("    %-22s %-14s %-12s %-10s %-22s"
          % (name, str(t), str(mn), str(degs), str(c) if ok else "NOT an eigenvector"))
    row({"part": "ab", "stage": name, "t": str(t), "min_d2": str(mn),
         "degrees": degs, "is_eigen": bool(ok),
         "c": str(c) if ok else None,
         "c_numeric": RR(c).str(digits=15) if ok else None})

# ------------------------------------------------------------------ (c) the gap
print("\n(c) the frustration gap")
c1 = res["cuboctahedron"]; cphi = res["icosahedron"]
gap = cphi - c1
print("    c(cuboctahedron) =", c1, "=", RR(c1).str(digits=15))
print("    c(icosahedron)   =", cphi, "=", RR(cphi).str(digits=15))
print("    gap = c(phi) - c(1) =", gap, "=", RR(gap).str(digits=15))
row({"part": "c", "c_cubocta": str(c1), "c_icosa": str(cphi),
     "gap": str(gap), "gap_numeric": RR(gap).str(digits=15)})

# ------------------------------------------------- (d) against kernel constants
print("\n(d) the gap against the kernel's wedge constants")
inv_phi3 = 1 / phi**3
wedge = K(1)/3 - 1/(2*phi)
wedge_alt = 1 / (6 * phi**4)
tests = [
    ("gap == sqrt5 - 2", gap == sq5 - 2),
    ("gap == 1/phi^3  (unit_obstruction)", gap == inv_phi3),
    ("norm(gap) == 1", (gap * (1/phi**3).galois_conjugate() if False else gap.norm()) == 1),
    ("wedge_identity: 1/3 - 1/(2phi) == 1/(6 phi^4)", wedge == wedge_alt),
    ("gap == 6*phi*wedge", gap == 6 * phi * wedge),
    ("phi^4 + phi^-4 == 7", phi**4 + phi**(-4) == 7),
]
for nm, val in tests:
    print("    %-46s %s" % (nm, val))
    row({"part": "d", "test": nm, "holds": bool(val)})
print("    1/phi^3        =", RR(inv_phi3).str(digits=15))
print("    wedge 1/(6phi^4) =", RR(wedge_alt).str(digits=15))
print("    gap / wedge    =", gap / wedge, "=", RR(gap / wedge).str(digits=15))
row({"part": "d_values", "inv_phi3": RR(inv_phi3).str(digits=15),
     "wedge": RR(wedge_alt).str(digits=15),
     "gap_over_wedge": str(gap / wedge),
     "gap_over_wedge_num": RR(gap / wedge).str(digits=15),
     "gap_norm": str(gap.norm())})

# --------------------------------------------------------------- (e) spectra
print("\n(e) full adjacency spectra, with the linear triplet located")
for name, t in [("cuboctahedron", K(1)), ("icosahedron", phi)]:
    V = verts(t)
    n = len(V)
    d2 = {(i, j): (V[i]-V[j]).dot_product(V[i]-V[j]) for i in range(n) for j in range(n) if i != j}
    mn = min((v for v in d2.values() if v != 0), key=lambda z: RR(z))
    A = matrix(K, n, n, lambda i, j: 1 if i != j and d2[(i, j)] == mn else 0)
    cp = A.charpoly()
    print("    %-16s charpoly = %s" % (name, cp.factor()))
    row({"part": "e", "stage": name, "charpoly": str(cp.factor()),
         "linear_eigenvalue": str(res[name])})

fh.close()
print("\nwrote", OUT)
