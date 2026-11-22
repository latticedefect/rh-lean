# Quick test (scratch, not a receipt): fixed and periodic points of the golden compression G = C^6 + C^-6 on E8.
# Tom 2026-11-22: "so how many compression points are there across them". G maps E8 onto itself (G(G + 1) = 1), shrinking the
# physical 4-space by 1/phi. (1) Centres: x is the centre of the lattice-affine compression x -> Gx + b iff (I - G)x = b; count
# via det(I - G). (2) Points of one E8 cell (the torus R^8/E8) that return after k compressions: |det(G^k - I)|, against
# (L_k - 1 - (-1)^k)^4 with L_k the Lucas numbers.
import numpy as np, itertools
e = np.eye(8)
simple = [np.array([.5, -.5, -.5, -.5, -.5, -.5, -.5, .5]), e[0] + e[1]] + [e[k] - e[k - 1] for k in range(1, 7)]
def refl(a): return np.eye(8) - 2 * np.outer(a, a) / a.dot(a)
C = np.eye(8)
for a in simple: C = C @ refl(a)
G = np.linalg.matrix_power(C, 6) + np.linalg.matrix_power(C, 24)
B = np.array(simple).T                      # basis of E8 (columns = simple roots)
Gz = np.linalg.solve(B, G @ B)              # G in the E8 basis
print("G in the E8 basis is an integer matrix:", np.allclose(Gz, np.round(Gz)), " det G =", round(np.linalg.det(Gz)),
      " G^2 + G - 1 = 0:", np.allclose(Gz @ Gz + Gz - np.eye(8), 0))
print("det(I - G) =", round(np.linalg.det(np.eye(8) - Gz)))
L = [2, 1]
for k in range(2, 13): L.append(L[-1] + L[-2])
for k in range(1, 11):
    d = round(abs(np.linalg.det(np.linalg.matrix_power(Gz, k) - np.eye(8))))
    pred = (L[k] - 1 - (-1) ** k) ** 4
    print(f"k = {k:2d}: points of one cell back after k compressions |det(G^k - I)| = {d:>12d}   (L_k - 1 - (-1)^k)^4 = {pred:>12d}")
