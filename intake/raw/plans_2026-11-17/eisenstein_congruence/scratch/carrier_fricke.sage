# Quick test (H102), not a receipt. Run from the repository root:
#   sage intake/raw/plans_2026-11-17/eisenstein_congruence/scratch/carrier_fricke.sage
# Mazur's Eisenstein ideal contains 1 + w_p, so for an odd prime r | n_q a cusp eigenform congruent to the Eisenstein
# series mod a prime above r has w_p = -1 exactly. On the sealed data the involution c_q.fr (Frobenius on the
# supersingular classes) is the Fricke datum. Test: on the cusp space (sum x = 0, B^T acting) split by the permutation
# matrix P of fr into P = +1 and P = -1, which part holds the carrier factors of T_2 (f(3) = 0 mod r, r odd, r | n_q)?
import re
txt = open('Definitions/Def_RH_Tower_FillM8.lean').read()
pat = re.compile(r'def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[(.*?)\], !\[(.*?)\]⟩', re.S)
R = PolynomialRing(QQ, 'x'); x = R.gen()
tally = {+1: 0, -1: 0, 'split': 0}
for mt in pat.finditer(txt):
    q = int(mt.group(1)); n = int(mt.group(2))
    if not (is_prime(q) and 11 <= q <= 293): continue
    rows = eval(mt.group(3)); fr = [int(s) for s in mt.group(5).split(',')]
    B = matrix(QQ, n, n, lambda i, j: rows[i][j] if j < len(rows[i]) else 0)
    T = B.transpose()
    P = matrix(QQ, n, n, lambda i, j: 1 if fr[j] == i else 0)
    assert P * T == T * P
    N = ((q - 1) / 12).numerator()
    odd = [r for r in prime_divisors(N) if r != 2]
    cusp = matrix(QQ, [[1] * n]).right_kernel()
    line = []
    for s in [+1, -1]:
        V = cusp.intersection((P - s).right_kernel())
        if V.dimension() == 0:
            cp = R(1)
        else:
            Bm = V.basis_matrix()
            M = Bm.solve_left(Bm * T.transpose()).transpose() if False else None
            # restriction of T to V: columns T v for v in a basis of V, in that basis
            basis = V.basis()
            A = matrix(QQ, [V.coordinate_vector(T * v) for v in basis]).transpose()
            cp = A.charpoly('x')
        hit = [f for f, e in factor(cp) if any(ZZ(f(3)) % r == 0 for r in odd)] if cp != 1 else []
        line.append((s, V.dimension(), [f.degree() for f in hit]))
    where = [s for s, d, h in line if h]
    if odd:
        tally[where[0] if len(where) == 1 else 'split'] += 1
    print("%4d n_q=%4d odd r=%s  P=+1: dim %2d carrier degs %s   P=-1: dim %2d carrier degs %s" %
          (q, N, odd, line[0][1], line[0][2], line[1][1], line[1][2]))
print("levels with an odd r | n_q: carrier in P=+1 at %d, in P=-1 at %d, in both at %d" % (tally[+1], tally[-1], tally['split']))
