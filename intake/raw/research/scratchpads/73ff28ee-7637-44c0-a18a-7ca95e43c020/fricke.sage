R.<x> = QQ[]
rows = []
for N in prime_range(11, 200):
    M = ModularSymbols(N, 2, sign=1).cuspidal_subspace().new_subspace()
    golden = False; odd = 0; fields = []
    for A in M.decomposition():
        f = A.q_eigenform(3, 'a')
        a2 = f[2]
        mp = a2.minpoly() if hasattr(a2, 'minpoly') else x - a2
        mp = R(mp)
        if mp == x^2 + x - 1: golden = True
        w = A.atkin_lehner_operator(N).matrix()[0,0]   # Fricke eigenvalue on this Galois orbit
        if w == -1: odd += A.dimension()
        fields.append((A.dimension(), str(mp), int(w)))
    # Brandt module = Eisenstein (Fricke-even photon) + cusp forms; odd sector = cusp forms with w_N = -1
    rows.append((N, golden, odd, fields))
for N, g, odd, fields in rows:
    tag = 'GOLDEN' if g else '      '
    print('%4d %s  Fricke-odd dim %2d  phase = %2d pi   orbits %s' % (N, tag, odd, odd, fields if g else len(fields)))
