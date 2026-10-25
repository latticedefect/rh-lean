"""
207_certificate_in_cdc_basis.sage — 2026-07-11

The kernel certificate's object M = 3D - BD at level 167, rotated into
the CDC cycle-space coordinates (inputs: receipt 202 faces, Brandt data).
(a) rebuild B167 (BrandtModule(167).hecke_matrix(2), convention
    max(B_ij, B_ji) for the undirected multigraph), D = eichler weights
    diag; M = 3D - B*D; checks: M symmetric?, eigenvalues;
(b) the block's edge space: the 9 face indicator vectors in F2^21 ->
    lift to R^21; face-span rank; complete the cycle space (dim 8 =
    E - V + 1) with fundamental cycles from a spanning tree;
(c) the vertex-side rotation: faces live on EDGES; M lives on VERTICES
    (15). The vertex-side CDC structure: the flow classes partition
    edges into classes {1: 10, 2: 5, 3: 6} (receipt 204); each edge
    class induces a vertex-space quadratic form Q_c(v) = sum over edges
    (i,j) in class c of w_ij (v_i - v_j)^2-type Laplacian pieces (the
    graph Laplacian decomposition L = sum_c L_c). Compare: M vs the
    class Laplacians -- express M in the basis {photon direction
    (Eisenstein eigenvector), then eigenbasis} and report the Gram
    blocks of M against L_1, L_2, L_3 (traces, commutators' norms,
    simultaneous-block test);
(d) signature data: eigenvalue signs of M (PSD expected, kernel dim),
    per-class Laplacian PSD (automatic), the commutator norms
    ||[M, L_c]||_F -- if zero for all c, M and the CDC class structure
    are simultaneously diagonalizable (the certificate RESPECTS the
    CDC); report the numbers either way.
Output: _out/207_certificate_in_cdc_basis.json
"""
import json, os

OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUTDIR, exist_ok=True)

# (a) Brandt data at 167
B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
Bsym = matrix(ZZ, n, n, lambda i, j: max(B[i, j], B[j, i]) if i != j
              else B[i, i])
# Eichler weights: w_i = 1 except the two CM classes (1/2, 1/3 mass ->
# weight denominators 2, 3); read directly from B's structure: the mass
# formula weights are 1/|units/±1|; standard: D = diag of column sums
# compensating non-symmetry: B*D = D*B^T. Solve for D from that relation.
# D_i proportional: B_ij d_j = d_i B_ji => d_j / d_i = B_ij... use BFS.
d = [QQ(1)] * n
seen = [False] * n
seen[0] = True
stack = [0]
while stack:
    i = stack.pop()
    for j in range(n):
        if i != j and not seen[j] and (B[i, j] != 0 or B[j, i] != 0):
            # B_ij d_j = d_i B_ji
            if B[i, j] != 0:
                d[j] = d[i] * QQ(B[j, i]) / QQ(B[i, j])
                seen[j] = True
                stack.append(j)
scale = lcm([x.denominator() for x in d])
d = [x * scale for x in d]
D = diagonal_matrix(QQ, d)
eichler_ok = (B * D == D * B.transpose())
M = 3 * D - B * D
M_sym = (M == M.transpose())
M_eigs = sorted([float(x) for x in matrix(RDF, M).eigenvalues()])

# (b)+(c) the block and flow classes from receipts 202/204
with open(os.path.join(OUTDIR, "202_cdc_certificate_feed.json")) as fh:
    feed = json.load(fh)
edges = [tuple(e) for e in feed["block_edges"]]
with open(os.path.join(OUTDIR, "204_block_face_labels_f2cubed.json")) as fh:
    flow = json.load(fh)["167"]
phi = flow["phi"]

# class Laplacians on the 15 vertices (block edges only; vertex 12 and
# loops carry no block edge)
Ls = {}
for c in (1, 2, 3):
    L = matrix(QQ, n, n)
    for e, (i, j) in enumerate(edges):
        if phi[e] == c:
            L[i, i] += 1
            L[j, j] += 1
            L[i, j] -= 1
            L[j, i] -= 1
    Ls[c] = L

def fro(mat):
    return float(sqrt(sum(x * x for x in matrix(RDF, mat).list())))

comms = {str(c): float("%.6f" % fro(M * Ls[c] - Ls[c] * M))
         for c in (1, 2, 3)}
Lsum = Ls[1] + Ls[2] + Ls[3]
comm_total = float("%.6f" % fro(M * Lsum - Lsum * M))
# M against the class Laplacians: traces of products
grams = {str(c): float("%.6f" % (M * Ls[c]).trace()) for c in (1, 2, 3)}
# the photon direction: eigenvector of B for eigenvalue 3 (row sums 3)
ones = vector(QQ, [1] * n)
photon_is_3 = (B * ones == 3 * ones)
Mphoton = M * ones
photon_in_kernel = (Mphoton == 0 * ones)

out = {"n": int(n), "eichler_relation_ok": bool(eichler_ok),
       "weights": [str(x) for x in d],
       "M_symmetric": bool(M_sym),
       "M_eigs": [float("%.6f" % x) for x in M_eigs],
       "flow_class_sizes": {c: int(sum(1 for p in phi if p == int(c)))
                            for c in ("1", "2", "3")},
       "commutator_fro_M_Lc": comms,
       "commutator_fro_M_Lsum": comm_total,
       "trace_M_Lc": grams,
       "photon_row_sum_3": bool(photon_is_3),
       "photon_in_ker_M": bool(photon_in_kernel)}
print(json.dumps(out, indent=1))
with open(os.path.join(OUTDIR, "207_certificate_in_cdc_basis.json"),
          "w") as fh:
    json.dump(out, fh, indent=1)
print("saved")
