"""
211: the [111] dipole mode on the cuboctahedral shell, and its node set.

Computes, 2026-09-11:
  (a) the neighbour-sum identity  sum_{p' ~ p} p' = 2 p  for all 12 vertices
      of the FCC nearest-neighbour shell (exact integer arithmetic).  This is
      the proof that every linear function p -> p.v is an adjacency eigenvector
      with eigenvalue exactly 2.
  (b) the full spectrum of the 4-regular cuboctahedral shell graph, with
      multiplicities; the constant mode at the degree 4; the linear triplet at 2.
  (c) the node set of the [111] dipole f(p) = p.[111]: the level sets +2 / 0 / -2
      and the identification of the zero set with the six oriented {110}
      reciprocal normals of receipts 197/209/210.
  (d) the eigenvalue ratio lambda_dipole / lambda_constant.
  (e) the dipole under the [111] axial squeeze of receipt 210: whether
      p -> p.[111] remains an eigenvector of the squeezed shell graph.
  (f) control: the same neighbour-sum test on the icosahedral shell (t = phi
      jitterbug endpoint) and on the octahedral endpoint.

Stands on: receipts 04/197 (Miller normals), 04/209 (A_2 identification),
04/210 (3/6/3 split, involution fixed set), 11_qm/07 (graph conventions);
RiemannHypothesis/RicciClip.lean (B167R_mulVec_ones: degree mode at 3).

Outputs: _out/211_dipole_mode_on_the_cuboctahedral_shell.json (appended rows)
"""

import json, os, itertools

OUT = "_out/211_dipole_mode_on_the_cuboctahedral_shell.json"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(x):
    if isinstance(x, dict):  return {k: _san(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [_san(v) for v in x]
    if isinstance(x, bool): return x
    try:
        if x in ZZ: return int(x)
    except Exception:
        pass
    if hasattr(x, "is_integer") and not isinstance(x, (str, float)):
        try: return int(x)
        except Exception: pass
    if isinstance(x, (int, float, str)) or x is None: return x
    return str(x)

def row(d):
    fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

axis = vector(ZZ, (1, 1, 1))
shell = [vector(ZZ, p) for p in itertools.product([-1, 0, 1], repeat=3)
         if vector(ZZ, p).dot_product(vector(ZZ, p)) == 2]
n = len(shell)
idx = {tuple(v): i for i, v in enumerate(shell)}

def nbrs(v, pts, d2):
    return [w for w in pts if w != v and (v - w).dot_product(v - w) == d2]

# ------------------------------------------------- (a) the neighbour-sum identity
print("(a) neighbour-sum identity on the 12-vertex shell (min distance^2 = 2)")
allok = True
for v in shell:
    N = nbrs(v, shell, 2)
    s = sum(N, vector(ZZ, (0, 0, 0)))
    ok = (s == 2 * v)
    allok = allok and ok and len(N) == 4
    print("    p=%-12s deg=%d  sum(nbrs)=%-12s  == 2p : %s"
          % (str(tuple(v)), len(N), str(tuple(s)), ok))
    row({"part": "a", "p": [int(x) for x in v], "deg": len(N),
         "nbr_sum": [int(x) for x in s], "equals_2p": bool(ok)})
print("    ALL 12 vertices satisfy sum(nbrs) = 2p and deg = 4 :", allok)
row({"part": "a_summary", "identity_holds_all": bool(allok), "c": 2})

# ---------------------------------------------------------------- (b) spectrum
A = matrix(ZZ, n, n, lambda i, j: 1 if (shell[i] - shell[j]).dot_product(shell[i] - shell[j]) == 2 else 0)
print("\n(b) spectrum of the 4-regular cuboctahedral shell graph")
cp = A.charpoly()
print("    charpoly =", cp.factor())
spec = {}
for lam, mult in A.eigenvalues(extend=False) and sorted(
        [(l, cp.roots(QQ)) for l in []], key=lambda z: 0) or []:
    pass
ev = {}
for lam, mult in cp.roots(QQ):
    ev[lam] = mult
for lam in sorted(ev, reverse=True):
    print("    lambda = %-6s multiplicity %d" % (str(lam), ev[lam]))
    row({"part": "b", "lambda": str(lam), "multiplicity": int(ev[lam])})

# verify the two named modes directly
ones = vector(ZZ, [1] * n)
print("    A * 1 =", (A * ones)[0], "* 1 :", A * ones == 4 * ones)
dip = vector(ZZ, [v.dot_product(axis) for v in shell])
print("    A * f_[111] == 2 * f_[111] :", A * dip == 2 * dip)
lin_ok = True
for vv in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, -1, 0), (2, -3, 5)]:
    f = vector(ZZ, [v.dot_product(vector(ZZ, vv)) for v in shell])
    lin_ok = lin_ok and (A * f == 2 * f)
print("    every tested linear functional is a lambda=2 eigenvector :", lin_ok)
linspace = matrix(ZZ, [[v[k] for v in shell] for k in range(3)])
print("    dim span{p->p.e_k} =", linspace.rank())
row({"part": "b_summary", "degree_mode": 4, "dipole_eigenvalue": 2,
     "linear_all_eigen": bool(lin_ok), "linear_space_dim": int(linspace.rank()),
     "A1_eq_4": bool(A * ones == 4 * ones), "Adip_eq_2dip": bool(A * dip == 2 * dip)})

# ------------------------------------------------------------ (c) the node set
print("\n(c) level sets of the [111] dipole f(p) = p.[111]")
lev = {}
for v in shell:
    lev.setdefault(int(v.dot_product(axis)), []).append(tuple(v))
for L in sorted(lev, reverse=True):
    print("    f = %+d : %d vertices  %s" % (L, len(lev[L]), lev[L]))
    row({"part": "c", "level": L, "count": len(lev[L]),
         "vertices": [list(x) for x in lev[L]]})
normals = set()
for h in [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]:
    normals.add(h); normals.add(tuple(-vector(ZZ, h)))
zero_set = set(lev[0])
print("    zero set == receipts 197/209/210 oriented normals :", zero_set == normals)
print("    zero set size =", len(zero_set), " poles:", len(lev[2]), "/", len(lev[-2]))
row({"part": "c_summary", "zero_set_is_A2_hexagon": bool(zero_set == normals),
     "n_zero": len(zero_set), "n_north": len(lev[2]), "n_south": len(lev[-2]),
     "antisymmetric": bool(sorted(lev.keys()) == [-2, 0, 2])})

# --------------------------------------------------------------- (d) the ratio
print("\n(d) eigenvalue ratio")
print("    lambda_dipole / lambda_constant = 2/4 =", QQ(2) / QQ(4))
row({"part": "d", "ratio": str(QQ(2) / QQ(4))})

# ------------------------------------------------- (e) dipole under the squeeze
print("\n(e) the dipole under the [111] axial squeeze (receipt 210 family)")
nhat = vector(QQ, (1, 1, 1)) / 3
def sq(v, s):
    par = v.dot_product(axis) * nhat
    return (v - par) + s * par
for s in [QQ(1), QQ(3)/4, QQ(1)/2, QQ(1)/4, QQ(0)]:
    pts = [sq(v, s) for v in shell]
    d2s = sorted(set((pts[i] - pts[j]).dot_product(pts[i] - pts[j])
                     for i in range(n) for j in range(i + 1, n)))
    mn = d2s[0]
    As = matrix(QQ, n, n, lambda i, j: 1 if i != j and
                (pts[i] - pts[j]).dot_product(pts[i] - pts[j]) == mn else 0)
    degs = sorted(set(int(sum(As[i])) for i in range(n)))
    isev = False; lam = None
    Ad = As * dip
    nz = [k for k in range(n) if dip[k] != 0]
    if nz:
        lam = Ad[nz[0]] / dip[nz[0]]
        isev = (Ad == lam * dip)
    print("    s=%-5s min d2=%-8s degrees=%-10s dipole eigenvector: %-6s lambda=%s"
          % (str(s), str(mn), str(degs), str(isev), str(lam) if isev else "-"))
    row({"part": "e", "s": str(s), "min_d2": str(mn), "degrees": degs,
         "dipole_is_eigenvector": bool(isev),
         "lambda": str(lam) if isev else None})

# --------------------------------------------------------------- (f) controls
print("\n(f) controls: icosahedral and octahedral jitterbug endpoints")
phi = (1 + sqrt(5)) / 2
def jitter(t):
    out = []
    for (a, b) in [(1, t), (-1, t), (1, -t), (-1, -t)]:
        out += [vector(SR, (a, b, 0)), vector(SR, (0, a, b)), vector(SR, (b, 0, a))]
    return out
for name, t in [("icosahedron t=phi", phi), ("cuboctahedron t=1", SR(1))]:
    pts = jitter(t)
    m = len(pts)
    d2s = sorted(set(((pts[i] - pts[j]).dot_product(pts[i] - pts[j])).simplify_full()
                     for i in range(m) for j in range(i + 1, m)))
    d2s = [x for x in d2s if x != 0]
    mn = min(d2s, key=lambda z: RR(z))
    bad = 0
    for v in pts:
        N = [w for w in pts if w != v and
             bool((((v - w).dot_product(v - w)) - mn).simplify_full() == 0)]
        s = sum(N, vector(SR, (0, 0, 0)))
        if not bool((s - 2 * v).simplify_full() == 0):
            bad += 1
    print("    %-20s |V|=%d  min d2=%-14s  sum(nbrs)=2p fails at %d vertices"
          % (name, m, str(mn), bad))
    row({"part": "f", "shape": name, "nV": m, "min_d2": str(mn), "failures": bad})

fh.close()
print("\nwrote", OUT)
