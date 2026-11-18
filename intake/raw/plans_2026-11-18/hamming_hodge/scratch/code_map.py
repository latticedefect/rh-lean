"""code_map (quick test, 2026-11-18; Tom: "Yes, try the map"): the Weil form through the extended Hamming code.

The map, fixed, no free coefficient: a level-4 window g (coefficients u on the first J even Legendre modes, orthonormal)
goes to x(g) in R^8 with axis 0 = the photon coordinate <c^, u> (c the pole-moment vector; the code's parity digit) and
axes 1..7 = the first seven photon-free modes (Gram-Schmidt of the modes against c^; the data digits).
The question (ym_gap's pole-paid form P + c phi^2 = sum a_k l_k^2, GapCertificate.PolePaid): on that cell, is the
pole-free Weil form A (B of two_block_n3's mats file) a nonnegative combination of the squares of the 15 nonzero
codeword forms l_w(x) = sum_{i in w} x_i of RM(1,3) (= the rows named Hamming of Moxness's appendix B, E8Names), up to
a multiple of the photon square x_0^2 of either sign (the payment)?
Measured: relative Frobenius residual of the nonnegative least-squares fit, best over the 5040 orderings of the data
axes (the photon stays on axis 0), against
  (1) random families: 14 random four-sets and the full set (the code's weight distribution), same best-over-orderings;
  (2) the same spectrum in random coordinates (random orthogonal conjugate of the cell matrix), code family;
  (3) the control matrix of two_block_n3 (prime weights x 1.01, whose photon-free minimum is negative).
Usage (repo root): sage -python intake/raw/plans_2026-11-18/hamming_hodge/scratch/code_map.py
"""
import json, itertools, os, sys
import numpy as np
from scipy.optimize import nnls

HERE = os.path.dirname(os.path.abspath(__file__))
TB = os.path.join(HERE, "..", "..", "two_block_n3", "scratch")
rng = np.random.default_rng(20261118)

def load(name):
    D = json.load(open(os.path.join(TB, name)))
    B = np.array([[float(x) for x in row] for row in D["B"]])
    b = np.array([float(x) for x in D["b"]])
    return B, b, D

def cell(B, b):
    # Householder QR of [c, e_0, ..., e_{J-1}] (a first version used one-pass Gram-Schmidt, which lost orthogonality:
    # its seventh data axis had c . z = -0.9988, i.e. it was the photon; corrected 2-step below and asserted)
    J = len(b)
    c = b / np.linalg.norm(b)
    Q, _ = np.linalg.qr(np.column_stack([c, np.eye(J)]))
    Z = Q[:, :8].copy()
    if Z[:, 0] @ c < 0: Z[:, 0] = -Z[:, 0]
    assert np.abs(Z.T @ Z - np.eye(8)).max() < 1e-12
    assert np.abs(Z[:, 1:].T @ c).max() < 1e-12, Z[:, 1:].T @ c
    assert abs(Z[:, 0] @ c - 1) < 1e-12
    return Z.T @ B @ Z                     # 8 x 8, axis 0 the photon, axes 1..7 photon-free low modes

# RM(1,3): span of 11111111, 11110000, 11001100, 10101010; axis i <-> bit 7 - i (leftmost digit = axis 0)
gens = [0b11111111, 0b11110000, 0b11001100, 0b10101010]
words = set()
for m in range(16):
    w = 0
    for k in range(4):
        if m >> k & 1: w ^= gens[k]
    words.add(w)
words = sorted(words)
assert sorted(words) == sorted([0, 240, 204, 195, 170, 165, 153, 150, 105, 102, 90, 85, 60, 51, 15, 255]), words
def axes(w): return [i for i in range(8) if (w >> (7 - i)) & 1]
CODE = [axes(w) for w in words if w]      # 14 four-sets and the full set

iu = np.triu_indices(8)
def vec(M): return M[iu] * np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0))   # Frobenius-isometric coordinates
E00 = np.zeros((8, 8)); E00[0, 0] = 1.0

def design(family, perm):
    cols = []
    for S in family:
        l = np.zeros(8)
        for i in S: l[perm[i]] = 1.0
        cols.append(vec(np.outer(l, l)))
    cols += [vec(E00), -vec(E00)]          # the payment, either sign
    return np.array(cols).T

def residual(M, family, perm):
    A = design(family, perm)
    a, r = nnls(A, vec(M))
    return r / np.linalg.norm(vec(M)), a

PERMS = [(0,) + p for p in itertools.permutations(range(1, 8))]
def best(M, family):
    out = min((residual(M, family, p)[0], p) for p in PERMS)
    return out

def random_family():
    fam = set()
    while len(fam) < 14:
        fam.add(tuple(sorted(rng.choice(8, 4, replace=False))))
    return [list(S) for S in fam] + [list(range(8))]

def main():
    B, b, D = load("mats80_dps100.json")
    M = cell(B, b)
    ev = np.linalg.eigvalsh(M)
    print(f"# code_map quick test, level x = {D['x']}, J = {D['J']}, dps {D['dps']}, primes {D['primes']}")
    print(f"cell matrix (photon on axis 0): eigenvalues {np.array2string(ev, precision=4)}")
    print(f"photon-free 7x7 block eigenvalues {np.array2string(np.linalg.eigvalsh(M[1:,1:]), precision=4)}")
    r_id, a_id = residual(M, CODE, tuple(range(8)))
    r_best, p_best = best(M, CODE)
    classes = sorted({round(residual(M, CODE, p)[0], 12) for p in PERMS})
    print(f"code, canonical order (modes 0..6 on axes 1..7): residual {r_id:.4e}")
    print(f"code, best of 5040 orderings: residual {r_best:.4e} at {p_best}; distinct values over orderings: {len(classes)}")
    print(f"  smallest five: {[f'{c:.4e}' for c in classes[:5]]}; largest: {classes[-1]:.4e}")
    _, a = residual(M, CODE, p_best)
    print(f"  weights at the best ordering (15 words, payment +, payment -): {np.array2string(a, precision=3)}")
    NR = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rr = [best(M, random_family())[0] for _ in range(NR)]
    rr = np.array(rr)
    print(f"(1) random families x {NR}, best of 5040 each: min {rr.min():.4e}, median {np.median(rr):.4e}, "
          f"fraction <= code {np.mean(rr <= r_best):.3f}")
    rs = []
    for _ in range(NR):
        Q, _ = np.linalg.qr(rng.standard_normal((8, 8)))
        rs.append(best(Q @ M @ Q.T, CODE)[0])
    rs = np.array(rs)
    print(f"(2) same spectrum, random coordinates x {NR}, code family: min {rs.min():.4e}, median {np.median(rs):.4e}, "
          f"fraction <= code {np.mean(rs <= r_best):.3f}")
    Bc, bc, Dc = load("mats80_ctrl.json")
    Mc = cell(Bc, bc)
    rc, pc = best(Mc, CODE)
    print(f"(3) control matrix (comb {Dc['comb']}, photon-free min {Dc['lam_c_mp']}): code best residual {rc:.4e}; "
          f"cell eigenvalues {np.array2string(np.linalg.eigvalsh(Mc), precision=4)}")
    # (4) variant: the 120 roots of E8 up to sign (Construction A on this code: the 112 of D8 and the 128 half-integer
    # ones whose sign word is a codeword, hamming_half) as the linear forms l_k, canonical axes; control: 120 random
    # vectors of norm sqrt 2.
    # Construction A frame (ym_gap ProjectedAreas: 224 with +-1 on a weight-4 codeword, and the 16 +-2 e_k, doubled):
    # roots up to sign = sqrt 2 e_i (8) and (+-1 on w)/sqrt 2 with the first entry + (14 * 8 = 112): 120.
    roots = []
    for i in range(8):
        v = np.zeros(8); v[i] = np.sqrt(2); roots.append(v)
    for S in CODE:
        if len(S) != 4: continue
        for signs in itertools.product((1, -1), repeat=3):
            v = np.zeros(8); v[S[0]] = 1
            for t, s in zip(S[1:], signs): v[t] = s
            roots.append(v / np.sqrt(2))
    roots_all = len(roots)
    assert roots_all == 120, roots_all
    G = np.array(roots) @ np.array(roots).T
    assert set(np.round(np.diag(G), 9)) == {2.0} and set(np.round(G[np.triu_indices(120, 1)], 9)) <= {-1.0, 0.0, 1.0}
    def fit_vectors(M, vs):
        A = np.array([vec(np.outer(v, v)) for v in vs] + [vec(E00), -vec(E00)]).T
        a, r = nnls(A, vec(M)); return r / np.linalg.norm(vec(M))
    print(f"(4) E8 roots up to sign as forms ({roots_all}): residual {fit_vectors(M, roots):.4e}; control matrix "
          f"{fit_vectors(Mc, roots):.4e}")
    rv = []
    for _ in range(NR):
        V = rng.standard_normal((roots_all, 8)); V = V / np.linalg.norm(V, axis=1, keepdims=True) * np.sqrt(2)
        rv.append(fit_vectors(M, list(V)))
    rv = np.array(rv)
    r4 = fit_vectors(M, roots)
    print(f"    random {roots_all} vectors of norm sqrt 2 x {NR}: min {rv.min():.4e}, median {np.median(rv):.4e}, "
          f"fraction <= roots {np.mean(rv <= r4):.3f}")

if __name__ == "__main__":
    main()
