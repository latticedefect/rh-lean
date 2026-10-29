# phi_spiral: Parts 1-3 (receipt compute/receipts/2026-10-29_phi_spiral/). Run with `sage -python`.
#   sage -python ps_core.py part1 <out.json> [p ...]
#   sage -python ps_core.py part2 <out.json> [p ...]
#   sage -python ps_core.py part3 <out.json> <pmax>
# Conventions: Brandt matrices act on column vectors (rows sum to sigma_1(n)); w_p = Atkin-Lehner eigenvalue,
# a_p = -w_p, root number eps = -w_p. phi = (1 + sqrt5)/2; embedding of the golden orbit fixed by a_2 = phi - 1 = 1/phi.
from sage.all import (BrandtModule, Newforms, matrix, identity_matrix, QQ, ZZ, PolynomialRing, QuadraticField,
                      prime_range, primes, legendre_symbol, pari, vector, kronecker_symbol)
import json, sys, time, itertools

R = PolynomialRing(QQ, 'x'); x = R.gen()
GOLD = x**2 + x - 1
GOLDEN6 = [23, 67, 107, 167, 191, 199]


def lattice_basis(V, H):
    """Z-basis (columns) of V cap Z^H, V a QQ-subspace of QQ^H."""
    M = V.basis_matrix()
    d = M.denominator()
    Mz = matrix(ZZ, d * M)
    S = Mz.saturation()
    S = S.LLL()
    return S.transpose()          # H x r, columns


def part1(p):
    t0 = time.time()
    B = BrandtModule(p)
    H = int(B.dimension())
    T2 = matrix(QQ, B.hecke_matrix(2))
    V = (T2 * T2 + T2 - identity_matrix(QQ, H)).right_kernel()
    r = int(V.dimension())
    U = lattice_basis(V, H)
    UQ = matrix(QQ, U)
    out = {'p': p, 'H': H, 'golden_block_dim': r}
    acts = {}
    for l in prime_range(2, 51):
        if l == p:
            continue
        Tl = matrix(QQ, B.hecke_matrix(l))
        TU = Tl * UQ
        A = UQ.solve_right(TU)
        assert UQ * A == TU, "V not T_%d-stable" % l
        acts[l] = A
    Tp = matrix(QQ, B.hecke_matrix(p))
    Ap = UQ.solve_right(Tp * UQ)
    out['B_p_on_block'] = [[str(c) for c in row] for row in Ap.rows()]
    out['all_integral'] = all(all(c in ZZ for c in A.list()) for A in acts.values())
    A2 = acts[2]
    out['T2_lattice'] = [[int(c) for c in row] for row in A2.rows()]
    out['T2_charpoly'] = str(A2.charpoly())
    if r != 2:
        out['note'] = 'block not 2-dimensional'
        return out
    I2 = identity_matrix(QQ, 2)
    span = matrix(QQ, [I2.list(), A2.list()]).transpose()
    rows = {}
    K5 = QuadraticField(5, 's'); s = K5.gen(); phi = (1 + s) / 2
    for l, A in acts.items():
        c = span.solve_right(vector(QQ, A.list()))
        a, b = c[0], c[1]
        affine = (a * I2 + b * A2 == A)
        al = a + b * (phi - 1)          # eigenvalue in the embedding a_2 = phi - 1
        xx, yy = a - b, b                # a_l = xx + yy*phi
        mp = A.charpoly()
        mp_expected = (x - al) * (x - al.galois_conjugate()) if hasattr(al, 'galois_conjugate') else None
        rows[l] = {'matrix': [[int(v) for v in rw] for rw in A.rows()], 'charpoly': str(mp),
                   'affine_in_T2': [str(a), str(b)], 'affine_exact': bool(affine),
                   'a_l_x_plus_y_phi': [str(xx), str(yy)],
                   'charpoly_matches_conjugate_pair': bool(R(mp) == R(mp_expected)),
                   'integral_coeffs': bool(a in ZZ and b in ZZ)}
    out['T_l'] = {str(l): v for l, v in rows.items()}
    # multiplier ring O(L) = centraliser of T2 in M_2(Z)
    A2z = matrix(ZZ, A2)
    lin = []
    for i, j in itertools.product(range(2), range(2)):
        E = matrix(ZZ, 2, 2, 0); E[i, j] = 1
        lin.append((E * A2z - A2z * E).list())
    C = matrix(ZZ, lin).left_kernel().basis_matrix()   # rows: Z-basis of centraliser (as 4-vectors)
    Zspan_T2 = matrix(ZZ, [identity_matrix(ZZ, 2).list(), A2z.list()])
    coords = C.transpose().solve_right(Zspan_T2.transpose()).transpose()
    out['index_ZT2_in_centraliser'] = int(abs(coords.det()))
    disc = A2.trace()**2 - 4 * A2.det()
    out['disc_ZT2'] = int(disc)
    out['conductor_of_ZT2_in_Zphi'] = int((disc / 5).sqrt()) if (disc / 5).is_square() else str(disc)
    hecke_vecs = [identity_matrix(ZZ, 2).list()] + [matrix(ZZ, A).list() for A in acts.values()]
    Hs = matrix(ZZ, hecke_vecs).row_module().basis_matrix()
    coordsH = C.transpose().solve_right(Hs.transpose()).transpose()
    out['index_Hecke_span_in_centraliser'] = int(abs(coordsH.det())) if coordsH.nrows() == 2 else 'rank %d' % coordsH.nrows()
    # Fibonacci basis: if charpoly(T2) = x^2 + x - 1, A = -T2 has charpoly x^2 - x - 1; find c2 with det[A c2, c2] = +-1
    F = matrix(ZZ, [[1, 1], [1, 0]])
    if R(A2.charpoly()) == GOLD:
        A = -A2z
        found = None
        for n1 in range(-3, 4):
            for n2 in range(-3, 4):
                c2 = vector(ZZ, [n1, n2])
                c1 = A * c2
                P = matrix(ZZ, [list(c1), list(c2)]).transpose()
                if abs(P.det()) == 1:
                    assert P.inverse() * A * P == F
                    found = P
                    break
            if found is not None:
                break
        out['fibonacci_P'] = [[int(v) for v in rw] for rw in found.rows()]
        out['fibonacci_check'] = 'P^-1 (-T2) P = [[1,1],[1,0]]'
        W = U * found                    # Brandt-module coordinates of the Fibonacci basis
        out['fibonacci_basis_in_ZH'] = [[int(v) for v in W.column(k)] for k in range(2)]
    out['lattice_basis_in_ZH'] = [[int(v) for v in U.column(k)] for k in range(U.ncols())]
    out['seconds'] = round(time.time() - t0, 2)
    return out


def features(p):
    return {'mod5': p % 5, 'mod8': p % 8, 'mod12': p % 12, 'mod120': p % 120,
            'leg_5_p': int(legendre_symbol(5, p)), 'leg_p_5': int(legendre_symbol(p, 5)),
            'pm1_mod5': bool(p % 5 in (1, 4))}


def orbit_info(f, p):
    K = f.hecke_eigenvalue_field()
    deg = int(K.degree()) if K is not QQ else 1
    a2 = f[2]
    mp2 = R(a2.minpoly()) if deg > 1 else x - QQ(a2)
    w = int(f.atkin_lehner_eigenvalue(p))
    ap = int(f[p])
    return K, deg, mp2, w, ap


def part2(p):
    t0 = time.time()
    N = Newforms(p, names='a')
    orbits = []
    dplus = dminus = 0
    gold = None
    for f in N:
        K, deg, mp2, w, ap = orbit_info(f, p)
        orbits.append({'deg': deg, 'minpoly_a2': str(mp2), 'w_p': w, 'a_p': ap})
        if w == 1:
            dplus += deg
        else:
            dminus += deg
        if mp2 == GOLD:
            gold = {'field': str(K.defining_polynomial()), 'deg': deg, 'w_p': w, 'a_p': ap, 'eps': -w,
                    'a_p_eq_minus_w_p': ap == -w}
    pari('mf=mfinit([%d,2],0); EB=mfeigenbasis(mf);' % p)
    nb = int(pari('#EB'))
    emb = []
    for i in range(1, nb + 1):
        mp = pari('minpoly(Mod(mfcoef(EB[%d],2), mffields(mf)[%d]))' % (i, i)) if int(pari('poldegree(mffields(mf)[%d])' % i)) > 0 else None
        if mp is None or str(mp) != 'x^2 + x - 1':
            continue
        pari('LL=lfunmf(mf,EB[%d]);' % i)
        for j in (1, 2):
            emb.append({'a2': float(pari('real(lfunan(LL[%d],2)[2])' % j)),
                        'order_at_centre': int(pari('lfunorderzero(LL[%d])' % j)),
                        'root_number': int(pari('round(real(lfunrootres(LL[%d])[3]))' % j)),
                        'L_at_1': float(pari('real(lfun(LL[%d],1))' % j)),
                        'Lprime_at_1': float(pari('real(lfun(LL[%d],1,1))' % j))})
    return {'p': p, 'dim_S2': int(sum(o['deg'] for o in orbits)), 'dim_w_plus': dplus, 'dim_w_minus': dminus,
            'orbits': orbits, 'golden_orbit': gold, 'embeddings': emb, 'features': features(p),
            'seconds': round(time.time() - t0, 2)}


def part3(pmax):
    rows = []
    for p in primes(11, pmax + 1):
        N = Newforms(int(p), names='a')
        for k, f in enumerate(N):
            K, deg, mp2, w, ap = orbit_info(f, int(p))
            r = {'p': int(p), 'orbit': k, 'deg': deg, 'minpoly_a2': str(mp2), 'w_p': w, 'eps': -w,
                 'strict_golden': mp2 == GOLD}
            if deg == 1:
                r['field'] = 'Q'
                r['contains_sqrt5'] = False
            elif deg == 2:
                d = ZZ(K.discriminant()).squarefree_part()
                KK = QuadraticField(d, 'v')
                u = KK.units()[0]
                r.update({'d': int(d), 'disc': int(KK.discriminant()), 'fund_unit': str(u),
                          'unit_norm': int(u.norm()), 'contains_sqrt5': int(d) == 5})
            else:
                r['field_poly'] = str(K.defining_polynomial())
                r['field_disc'] = int(K.discriminant())
                r['contains_sqrt5'] = bool(K(5).is_square())
            rows.append(r)
        print('p=%d orbits=%d' % (p, len(N)), flush=True)
    return rows


if __name__ == '__main__':
    mode, outp = sys.argv[1], sys.argv[2]
    t0 = time.time()
    if mode == 'part1':
        ps = [int(a) for a in sys.argv[3:]] or GOLDEN6
        res = [part1(p) for p in ps]
    elif mode == 'part2':
        ps = [int(a) for a in sys.argv[3:]] or GOLDEN6
        res = [part2(p) for p in ps]
    else:
        res = part3(int(sys.argv[3]))
    json.dump({'mode': mode, 'results': res, 'seconds': round(time.time() - t0, 1)}, open(outp, 'w'), indent=1,
              default=str)
    print('wrote', outp, round(time.time() - t0, 1), 's')
