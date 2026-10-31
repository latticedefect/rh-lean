# icosian_167 core: the icosian ring I (maximal order of (-1,-1) over Q(sqrt5)), an element pi of reduced norm 167,
# the Eichler order O = I cap pi I pi^-1, right ideals as rank-8 Z-lattices, p-neighbours, class invariants, exact
# equivalence tests (J = alpha*I iff (J:I)_l has an element of reduced norm nu_J/nu_I).
# The 120 units are built as in main:compute/sage/icosian_e8/icosian_e8.sage (copied).
# Coordinates: q = sum_t (a_t + b_t*phi) e_t, e = (1, i, j, k); row vector (a0, b0, a1, b1, a2, b2, a3, b3) over QQ.
from sage.all import (QuadraticField, QuaternionAlgebra, QQ, ZZ, GF, matrix, vector, block_diagonal_matrix,
                      Permutation, pari, identity_matrix, prod)
from itertools import product, permutations

K = QuadraticField(5, 's5'); s5 = K.gen(); phi = (1 + s5) / 2; phib = (1 - s5) / 2
A = QuaternionAlgebra(K, -1, -1); qi, qj, qk = A.gens(); E = [A(1), qi, qj, qk]


def kco(c):  # c in K -> (x, y) with c = x + y*phi
    a, b = K(c).vector()
    return (a - b, 2 * b)


def coords(q):
    out = []
    for c in q.coefficient_tuple():
        out += list(kco(c))
    return vector(QQ, out)


def elt(v):
    return sum((v[2 * t] + v[2 * t + 1] * phi) * E[t] for t in range(4))


BAS = [elt(vector(QQ, [1 if r == c else 0 for c in range(8)])) for r in range(8)]
RM = [matrix(QQ, [coords(BAS[r] * BAS[s]) for r in range(8)]) for s in range(8)]  # coords(x*E_s) = coords(x)*RM[s]
LM = [matrix(QQ, [coords(BAS[s] * BAS[r]) for r in range(8)]) for s in range(8)]  # coords(E_s*x) = coords(x)*LM[s]


def Rmat(bv):  # right multiplication by the element with coords bv
    return sum(bv[s] * RM[s] for s in range(8) if bv[s] != 0)


def Lmat(bv):
    return sum(bv[s] * LM[s] for s in range(8) if bv[s] != 0)


def kvec(c):  # scalar c in K as an algebra coordinate vector
    x, y = kco(c)
    return vector(QQ, [x, y, 0, 0, 0, 0, 0, 0])


def Tr(c):
    return QQ(K(c).trace())


def G0(c):  # Tr_{K/Q}(nrd(x)*c) = x * G0(c) * x^T  (nrd = sum_t x_t^2)
    T = matrix(QQ, 2, 2, [Tr(phi ** (u + v) * c) for u in range(2) for v in range(2)])
    return block_diagonal_matrix([T] * 4)


# dual basis of Z[phi] for the trace form: c = Tr(c*DL[0]) + Tr(c*DL[1])*phi
DL = [(3 - phi) / 5, (-1 + 2 * phi) / 5]


def hnf(Mrows):
    Mrows = matrix(QQ, Mrows)
    d = Mrows.denominator()
    H = (d * Mrows).change_ring(ZZ).hermite_form(include_zero_rows=False)
    return matrix(QQ, H) / d


def dual(M):
    return M.inverse().transpose()


def intersect(M1, M2):
    return hnf(dual(hnf(dual(M1).stack(dual(M2)))))


def is_sub(Msmall, Mbig):  # rowspace(Msmall) subset of lattice(Mbig)
    X = Msmall * Mbig.inverse()
    return all(x in ZZ for x in X.list())


# ---------------- the icosian ring ----------------
def icosian_units():
    units = set()
    for e in E:
        for sg in [1, -1]:
            units.add(sg * e)
    for sg in product([1, -1], repeat=4):
        units.add((A(sg[0]) + sg[1] * qi + sg[2] * qj + sg[3] * qk) / 2)
    base = [0, 1, phib, phi]
    evenperms = [p for p in permutations(range(4)) if Permutation([x + 1 for x in p]).signature() == 1]
    for p in evenperms:
        for sg in product([1, -1], repeat=3):
            c = [base[0], sg[0] * base[1], sg[1] * base[2], sg[2] * base[3]]
            units.add(sum(c[t] * E[p[t]] for t in range(4)) / 2)
    units = sorted(units, key=lambda q: str(q.coefficient_tuple()))
    assert len(units) == 120 and all(u.reduced_norm() == 1 for u in units)
    return units


def is_order(M):
    Minv = M.inverse()
    for r in M.rows():
        for s in M.rows():
            v = r * Rmat(s) * Minv
            if not all(x in ZZ for x in v):
                return False
    return is_sub(matrix(QQ, [kvec(1), kvec(phi)]), M)


# ---------------- ideals ----------------
class Ideal:
    """A right O-ideal: basis M (8x8 over QQ, rows) and a totally positive generator nu of nrd(I) (an element of K)."""
    __slots__ = ('M', 'nu')

    def __init__(self, M, nu):
        self.M = M; self.nu = K(nu)

    def gram(self, c=None):  # 2*Tr(nrd(x)/nu) (even integral) in this basis
        c = 1 / self.nu if c is None else c
        return self.M * (2 * G0(c)) * self.M.transpose()


def colon_left(J, I):
    """(J : I)_l = {x : x*I subset J} as a basis matrix."""
    MJi = J.M.inverse()
    cols = [Rmat(b) * MJi for b in I.M.rows()]
    N = matrix(QQ, 8, 64, [x for row in zip(*[c.rows() for c in cols]) for v in row for x in v])
    # N = [N_1 | ... | N_8], H = {x : x N in Z^64}; functionals = columns of N
    F = hnf(N.transpose())
    return dual(F)


def qfmin_count(G, bound):
    Gp = pari(matrix(ZZ, G))
    r = Gp.qfminim(bound, 0)
    return int(r[0])


def qfmin_vecs(G, bound):
    Gp = pari(matrix(ZZ, G))
    r = Gp.qfminim(bound)
    V = r[2]
    return matrix(ZZ, V).transpose() if int(r[0]) > 0 else matrix(ZZ, 0, 8)


def equivalent(I, J):
    """True iff J = alpha*I for some alpha in B^x."""
    H = colon_left(J, I)
    G = H * (2 * G0(I.nu / J.nu)) * H.transpose()
    return qfmin_count(G, 4) > 0


def left_order_units(I):
    """#O_l(I)^1 = number of reduced-norm-1 elements of the left order."""
    H = colon_left(I, I)
    G = H * (2 * G0(K(1))) * H.transpose()
    return qfmin_count(G, 4)  # PARI counts v and -v


def invariant(I, T):
    """Multiset of beta = nrd(x)/nu (as (x, y), beta = x + y*phi) over x in I with Tr(beta) <= T, up to sign of x."""
    G = I.gram()
    X = qfmin_vecs(G, 2 * T)
    if X.nrows() == 0:
        return ()
    G0m = I.M * G0(DL[0] / I.nu) * I.M.transpose()
    G1m = I.M * G0(DL[1] / I.nu) * I.M.transpose()
    from collections import Counter
    a = [(r * G0m).dot_product(r) for r in X.rows()]
    b = [(r * G1m).dot_product(r) for r in X.rows()]
    return tuple(sorted(Counter(zip([int(x) for x in a], [int(y) for y in b])).items()))


class PrimeData:
    """A prime P = (pi_P) of Z[phi] (pi_P totally positive), with an idempotent e in O, e^2 = e mod P*O, of rank one."""

    def __init__(self, O, piP, ell, inert):
        self.pi = K(piP); self.ell = ell; self.inert = inert
        self.norm = int(self.pi.norm())
        self.Obas = O.M.rows()
        self.F = GF(ell)
        self.e = self._idem(O)

    def _idem(self, O):
        import itertools as it
        Minv = O.M.inverse()
        P = self.pi
        for cf in it.product(range(-1, 2), repeat=8):
            if not any(cf):
                continue
            t = sum(c * r for c, r in zip(cf, self.Obas))
            q = elt(t)
            n = K(q.reduced_norm()); tr = K(q.reduced_trace())
            if (n / P).is_integral() and not (tr / P).is_integral():
                # s = tr^-1 mod P
                Pid = K.ideal(P)
                kk = Pid.residue_field(); s = kk.lift(1 / kk(tr))
                ev = coords(q * s)
                ee = elt(ev)
                d = ee * ee - ee
                # check d in P*O
                dv = coords(d / P) * Minv
                assert all(x in ZZ for x in dv)
                return ev
        raise RuntimeError('no idempotent')


def neighbours(I, Pd):
    """The N(P)+1 right O-ideals J with P*I subset J subset I, nrd(J) = P nrd(I)."""
    ell = Pd.ell; F = Pd.F
    M = I.M; Minv = M.inverse()
    # right actions in I-coordinates (integral since I*O = I)
    Racts = [M * Rmat(b) * Minv for b in Pd.Obas]
    Re = M * Rmat(Pd.e) * Minv
    Rpi = M * Rmat(kvec(Pd.pi)) * Minv
    for X in Racts + [Re, Rpi]:
        assert all(x in ZZ for x in X.list())
    RactsF = [matrix(F, X) for X in Racts]
    W = matrix(F, Rpi).row_space()  # P*I / ell*I inside F^8 (0 if inert)
    Ve = matrix(F, Re).row_space() + W
    sub = set()
    out = []
    if Pd.inert:
        cands = [v for v in Ve if v != 0]
    else:
        # complement of W in Ve: two vectors; the N(P)+1 lines
        Q = Ve.quotient(W)
        assert Q.dimension() == 2
        l = Q.lift_map()
        v1, v2 = l(Q.basis()[0]), l(Q.basis()[1])
        cands = [v1 + c * v2 for c in F] + [v2]
    for v in cands:
        S = matrix(F, [v * X for X in RactsF]).row_space() + W
        key = tuple(tuple(r) for r in S.echelonized_basis_matrix().rows())
        if key in sub:
            continue
        sub.add(key)
        lifts = matrix(QQ, [[ZZ(x) for x in r] for r in S.basis()]) if S.dimension() else matrix(QQ, 0, 8)
        Jc = hnf(lifts.stack(ell * identity_matrix(QQ, 8)))
        out.append(Ideal(Jc * M, I.nu * Pd.pi))
    assert len(out) == Pd.norm + 1, (len(out), Pd.norm)
    return out
