import json
d = json.load(open('intake/raw/plans_2026-11-03/fill/m8_levels.json'))
items = d if isinstance(d, list) else d.get('levels', d)
items = items if isinstance(items, list) else [dict(v, q=int(k)) for k, v in items.items()]
R.<x> = QQ[]
for e in items:
    q = e.get('q') or e.get('p')
    if q not in (23, 67, 107, 167): continue
    B = matrix(QQ, e['B']).transpose()   # T2 = B^T, as in toCascadeLevel
    n = B.nrows(); fr = e['fr']
    P = matrix(QQ, n, n, lambda i, j: 1 if fr[i] == j else 0)   # (F x)_i = x_{fr i}
    print("q =", q, " charpoly T2 =", B.charpoly().factor())
    for f, mult in B.charpoly().factor():
        K = f(B).right_kernel()
        signs = []
        for v in K.basis():
            Pv = P * v
            signs.append('+' if Pv == v else ('-' if Pv == -v else 'mixed'))
        # Fricke on the whole f-block:
        Pk = matrix([P * v for v in K.basis()])
        ev = set()
        for sgn in (1, -1):
            if (Pk.transpose() - sgn * matrix(K.basis()).transpose()).rank() < K.dimension(): pass
        Mb = matrix(K.basis()).transpose()
        A = Mb.solve_right(P * Mb)
        print("   factor", f, " dim", K.dimension(), " Fricke on block: charpoly", A.charpoly().factor())
