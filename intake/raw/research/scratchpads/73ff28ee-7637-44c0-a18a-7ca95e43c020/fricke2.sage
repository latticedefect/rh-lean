R.<x> = QQ[]
for N in prime_range(11, 200):
    M = ModularSymbols(N, 2, sign=1).cuspidal_subspace().new_subspace()
    g = M.dimension(); bodd = 0; gold = None
    for A in M.decomposition():
        a2 = A.q_eigenform(3, 'a')[2]
        mp = R(a2.minpoly()) if hasattr(a2, 'minpoly') else x - a2
        w = A.atkin_lehner_operator(N).matrix()[0,0]
        if w == 1: bodd += A.dimension()          # Brandt Fricke sign = -w
        if mp == x^2 + x - 1: gold = 'odd' if w == 1 else 'even'
    H = g + 1                                     # Brandt dimension = supersingular classes
    print('%4d  H=%2d  Brandt-odd=%2d (swapped pairs)  fixed=%2d  %s' % (N, H, bodd, H - 2*bodd, ('GOLDEN plane is Brandt-' + gold) if gold else ''))
