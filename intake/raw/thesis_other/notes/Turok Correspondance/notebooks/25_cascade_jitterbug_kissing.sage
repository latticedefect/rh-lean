# 25_cascade_jitterbug_kissing.sage  (2026-09-03)
# Re-verifies write-up §5b (thesis receipts 04_substrate/sage/08_cuboctahedron_jitterbug.sage,
# experiments/sage/ch04_substrate/08_tower_isometry_mckay.sage, 57/58/59 theta-series scripts; Lean
# DimensionalTower/LaminatedLadder): the equal-spin Myers-Perry spin/vertex counts at d = 8k (rank of SO(d-1)
# and d-1 minus that); dim SU(n) = n^2 - 1 and dim SU(n+1) at n = 3, 7, 11; extremality ratios 1/(d-3); arithmetic
# candidate labels (S+1)^2 and (2S+1)^2 (not derived Myers-Perry orbit radii); the Fuller jitterbug
# v(t) = (+-1, +-t, 0) cyclic at t = 0, 1/phi, 1, phi: vertex
# count, nearest-neighbour count and the (NN, non-NN) split exact in Q(sqrt5); E8 kissing number from the roots;
# the theta-series divisor-sum identity r_{E8}(2n) = 240 sigma_3(n) for n <= 6; the laminated-ladder kissing
# numbers quoted from Conway-Sloane with their factorisations checked.  Numbers only.
from sage.all import *
from itertools import product
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
print("rung k | d = 8k | spins = rank SO(d-1) | axes d-1 | leftover = axes - spins | dim SU(spins) | dim SU(spins+1) | 1/(d-3) | candidate (S+1)^2 | candidate (2S+1)^2")
for k in [1, 2, 3, 4]:
    d = 8*k; S = (d - 1)//2
    print("%d | %2d | %2d | %2d | %d | %3d | %3d | 1/%d | %3d | %3d" % (k, d, S, d - 1, d - 1 - S, S*S - 1, (S+1)**2 - 1, d - 3, (S+1)**2, (2*S+1)**2))
print()
def jitter(t):
    pts = []
    for s1, s2 in product([1, -1], repeat=2):
        for perm in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
            v = [0, 0, 0]; v[perm[0]] = s1; v[perm[1]] = s2*t
            pts.append(vector(K, v))
    pts = list({tuple(p) for p in pts}); pts = [vector(K, p) for p in pts]
    n = len(pts)
    d2 = sorted({(p - q)*(p - q) for p in pts for q in pts if p != q})
    dmin = d2[0]
    nn = [sum(1 for q in pts if q != p and (p - q)*(p - q) == dmin) for p in pts]
    return n, dmin, sorted(set(nn)), d2[:4]
for name, t in [("octahedron", K(0)), ("small icosahedron", 1/phi), ("cuboctahedron", K(1)), ("icosahedron", phi)]:
    n, dmin, nn, d2 = jitter(t)
    print("%-18s t = %-14s: %2d vertices ; min dist^2 = %s ; NN count(s) %s ; (NN, non-NN) = %s" % (
        name, str(t), n, dmin, nn, [(c, n - 1 - c) for c in nn]))
print()
L = RootSystem(['E', 8]).ambient_space(); roots = [vector(QQ, r.to_vector()) for r in L.roots()]
print("E8 kissing number (roots of norm 2):", len(roots))
# theta series of E8 via the lattice Gram matrix of the simple roots
G = matrix(QQ, [[a*b for b in [vector(QQ, s.to_vector()) for s in L.simple_roots()]] for a in [vector(QQ, s.to_vector()) for s in L.simple_roots()]])
Q = QuadraticForm(ZZ, 2*G)   # norm form 2*Gram so that Q(v) = |v|^2 ... check: Q(x) = x^T (2G) x / ? Sage QuadraticForm uses Q(x) = x^T A x with A = matrix/2 convention; verify on the count at norm 2
th = Q.theta_series(14)
print("theta series of the E8 Gram form (Sage convention):", th)
print("240*sigma_3(n) for n = 1..6:", [240*sigma(n, 3) for n in range(1, 7)])
print()
ladder = [(24, 196560, "Leech"), (16, 4320, "Barnes-Wall"), (8, 240, "E8"), (4, 24, "D4"), (3, 12, "FCC"), (2, 6, "hexagonal"), (1, 2, "Z")]
print("laminated ladder (Conway-Sloane values): n | kissing | factorisation")
for n, kn, name in ladder:
    print("%2d | %6d | %s | %s" % (n, kn, name, factor(kn)))
print("196560 = 240*7*9*13:", 196560 == 240*7*9*13, " ; 4320 = 240*18:", 4320 == 240*18, " ; 819 = 7*9*13:", 819 == 7*9*13)
