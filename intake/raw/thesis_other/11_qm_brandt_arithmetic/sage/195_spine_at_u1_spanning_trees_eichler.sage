"""
195_spine_at_u1_spanning_trees_eichler.sage — 2026-09-11

The SPINE, not graph-RH.  Ch13 ss13.1.8: "the Eisenstein/zeta spine has NO Ramanujan
bound -- that spine is exactly classical RH."  The spine is the Eisenstein factor
(1-u)(1-qu) = the zeta(s)zeta(s-1) part, whose roots u = 1, 1/q are the two OFF-circle
roots of the pencil.  Its eigenvalue is unbounded in the tower, but its RESIDUE at u = 1
is exactly computable: for graph zetas that is the spanning-tree / class-number datum
(Hashimoto, Northshield), and in the framework the corresponding quantity is the Eichler
mass sum_i 1/w_i = (p-1)/12.

At p = 167:  (p-1)/12 = 166/12 = 83/6, which is exactly the constant in the letter's
G = (sum_i w_i^{-1}) Pi = (83/6) Pi.

Computed:
  A. det(I - u A(L_WB)) at p = 167, 197, 263, 349; order of vanishing at u = 1 and the
     leading coefficient there.
  B. the same for the 15x15 linear determinant det(I - uB) and the Bass pencil
     det(I - uB + 2u^2 I), for comparison of where u = 1 sits.
  C. the Eichler mass sum_i 1/w_i from the Brandt weights, vs (p-1)/12.
  D. spanning trees / arborescences of the flip graph (symmetrised and directed), and
     whether the u = 1 leading coefficient is an integer multiple of them.
  E. the alternating disjoint-cycle-system count at u = 1, i.e. det(I - A(L_WB)) itself
     -- the combinatorial value of the spine point.

Outputs: _out/195_spine_at_u1_spanning_trees_eichler.jsonl
"""
import json, os
OUT = "_out/195_spine_at_u1_spanning_trees_eichler.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

R = PolynomialRing(QQ, 'u'); u = R.gen()

def build_LWB(B):
    H = B.nrows()
    edges = [(i, j, c) for i in range(H) for j in range(H) for c in range(int(B[i, j]))]
    E = len(edges)
    def inv(e):
        i, j, c = e
        n = int(B[j, i]); return None if n == 0 else (j, i, c % n)
    A = matrix(ZZ, E, E, 0)
    for a, e in enumerate(edges):
        for b, f in enumerate(edges):
            if e[1] != f[0]: continue
            if e[0] == e[1] and f == e: continue
            ie = inv(e)
            if ie is not None and f == ie: continue
            A[a, b] = 1
    return A, E

for p in [167, 197, 263, 349]:
    Bm = BrandtModule(p)
    B = Bm.hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    A, E = build_LWB(B)
    say("=" * 70)
    say("p = %d   H = %d   |E| = %d" % (p, H, E))

    # ---- (A) L_WB determinant at u = 1
    fL = R(det(matrix.identity(QQ, E) - u * A.change_ring(QQ)))
    ordL = fL.valuation(u - 1)
    lead = (fL // (u - 1) ** ordL)(1)
    say("   det(I-uA(L_WB)): degree %d ; order of vanishing at u=1 = %d ; leading coeff there = %s"
        % (fL.degree(), ordL, lead))
    say("      value at u=1 : %s   (the alternating disjoint-cycle-system count)" % fL(1))

    # ---- (B) linear determinant and Bass pencil
    fB = R(det(matrix.identity(QQ, H) - u * B.change_ring(QQ)))
    fP = R(det(matrix.identity(QQ, H) - u * B.change_ring(QQ) + 2 * u ** 2 * matrix.identity(QQ, H)))
    say("   det(I-uB)      at u=1 : %s   (deg %d)" % (fB(1), fB.degree()))
    say("   Bass pencil    at u=1 : %s   (deg %d)" % (fP(1), fP.degree()))

    # ---- (C) Eichler mass
    mass = None; W = None
    for attr in ["monodromy_weights", "weights", "order_weights"]:
        if hasattr(Bm, attr):
            try:
                W = [ZZ(x) for x in getattr(Bm, attr)()]
                mass = sum(QQ(1) / QQ(wi) for wi in W)
                break
            except Exception:
                W = None; mass = None
    say("   Eichler mass sum 1/w_i = %s    (p-1)/12 = %s    equal: %s"
        % (mass, QQ(p - 1) / 12, mass == QQ(p - 1) / 12 if mass is not None else "n/a"))

    # ---- (D) spanning trees of the symmetrised flip graph
    S = matrix(ZZ, H, H, 0)
    for i in range(H):
        for j in range(H):
            if i != j: S[i, j] = int(B[i, j])
    Gu = Graph(S, format='adjacency_matrix', multiedges=True, loops=False)
    Lap = Gu.laplacian_matrix()
    kap = ZZ(Lap.delete_rows([0]).delete_columns([0]).det())
    say("   spanning trees of the symmetrised flip graph: %d" % kap)
    say("      leadcoeff(u=1)/kappa = %s" % (QQ(lead) / QQ(kap) if kap else "n/a"))

    row({"p": p, "H": int(H), "E": int(E),
         "LWB_degree": int(fL.degree()), "order_vanish_u1": int(ordL),
         "lead_at_u1": str(lead), "LWB_at_u1": str(fL(1)),
         "linear_at_u1": str(fB(1)), "pencil_at_u1": str(fP(1)),
         "eichler_mass": str(mass), "p_minus_1_over_12": str(QQ(p - 1) / 12),
         "mass_matches": bool(mass == QQ(p - 1) / 12) if mass is not None else None,
         "spanning_trees": int(kap),
         "lead_over_kappa": str(QQ(lead) / QQ(kap)) if kap else None})
fh.close()
say("\nwrote " + OUT)
