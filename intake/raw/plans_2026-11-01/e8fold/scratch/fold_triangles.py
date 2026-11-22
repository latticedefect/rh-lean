# Quick test (scratch, not a receipt): what the Elser-Sloane fold does to E8's triangles.
# Tom 2026-11-22: "but if you exchler sloan them you get triangles". E8Fold.lean: C = Coxeter element (order 30), its order-3
# part C^10 splits the 240 roots into 80 triangles; the golden fold G = C^6 + C^-6 (G^2 + G - 1 = 0) projects onto its
# 1/phi- and -phi-eigenspaces (Elser-Sloane), 120 roots on each of two shells. Here: project each C^10-triangle onto the
# 1/phi 4-space; check it stays a triangle, equilateral, summing to zero, and count triangles per shell. Also the plaquettes
# (3 roots pairwise inner product +1; 60480 of them): how many project to equilateral triangles.
import numpy as np, itertools
phi = (1 + 5 ** .5) / 2
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = np.zeros(8); v[i] = si; v[j] = sj; roots.append(v)
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0: roots.append(np.array(signs) / 2)
R = np.array(roots); assert len(R) == 240
e = np.eye(8)
simple = [np.array([.5, -.5, -.5, -.5, -.5, -.5, -.5, .5]), e[0] + e[1]] + [e[k] - e[k - 1] for k in range(1, 7)]
def refl(a): return np.eye(8) - 2 * np.outer(a, a) / a.dot(a)
C = np.eye(8)
for a in simple: C = C @ refl(a)
assert np.allclose(np.linalg.matrix_power(C, 30), np.eye(8))
G = np.linalg.matrix_power(C, 6) + np.linalg.matrix_power(C, 24)
w, V = np.linalg.eigh(G)
P1 = V[:, np.isclose(w, 1 / phi)]; P2 = V[:, np.isclose(w, -phi)]
print("eigenvalues of G:", np.round(sorted(w), 4), " dims:", P1.shape[1], P2.shape[1])
C10 = np.linalg.matrix_power(C, 10)
key = lambda v: tuple(np.round(v * 2).astype(int))
idx = {key(v): k for k, v in enumerate(R)}
seen, tris = set(), []
for k, v in enumerate(R):
    if k in seen: continue
    o = [k, idx[key(C10 @ v)], idx[key(C10 @ C10 @ v)]]
    seen.update(o); tris.append(o)
print("C^10 triangles:", len(tris), " roots in each sum to zero:",
      all(np.allclose(R[o].sum(0), 0) for o in tris), " pairwise inner products:", sorted({round(R[a].dot(R[b]), 6) for o in tris for a, b in itertools.combinations(o, 2)}))
proj = R @ P1
L = np.round((proj ** 2).sum(1), 6)
print("projected squared lengths (shells):", sorted(set(L)), " counts:", {s: int((L == s).sum()) for s in sorted(set(L))})
eq, shell_ct = 0, {}
for o in tris:
    p = proj[o]
    d = [np.linalg.norm(p[a] - p[b]) for a, b in itertools.combinations(range(3), 2)]
    if np.allclose(d, d[0]) and np.allclose(p.sum(0), 0): eq += 1
    s = L[o[0]]; shell_ct[s] = shell_ct.get(s, 0) + 1
print("projected C^10 triangles equilateral and zero-sum:", eq, "of", len(tris), " per shell:", shell_ct,
      " edge/radius:", round(np.linalg.norm(proj[tris[0][0]] - proj[tris[0][1]]) / np.linalg.norm(proj[tris[0][0]]), 6), "(sqrt 3 =", round(3 ** .5, 6), ")")
# plaquettes: unordered triples pairwise inner product +1
Gm = np.round(R @ R.T).astype(int)
plq = [(a, b, c) for a in range(240) for b in np.nonzero(Gm[a] == 1)[0] if b > a for c in np.nonzero((Gm[a] == 1) & (Gm[b] == 1))[0] if c > b]
print("plaquettes (pairwise +1):", len(plq))
peq = 0; same_shell = 0
for (a, b, c) in plq:
    p = proj[[a, b, c]]
    d = [np.linalg.norm(p[0] - p[1]), np.linalg.norm(p[1] - p[2]), np.linalg.norm(p[0] - p[2])]
    if np.allclose(d, d[0]): peq += 1
    if L[a] == L[b] == L[c]: same_shell += 1
print("plaquettes projecting to equilateral triangles:", peq, " with all three vertices on one shell:", same_shell)

from collections import Counter
# the 600-cell on each shell: faces = triples of mutually adjacent vertices (cos = phi/2)
for s in sorted(set(L)):
    ids = np.nonzero(L == s)[0]; Q = proj[ids] / np.sqrt(s)
    A = np.isclose(Q @ Q.T, phi / 2)
    faces = sum(1 for i, j, k in itertools.combinations(range(len(ids)), 3) if A[i, j] and A[j, k] and A[i, k])
    print(f"shell {s}: vertices {len(ids)}, edges {int(A.sum() // 2)}, triangular faces {faces}")
