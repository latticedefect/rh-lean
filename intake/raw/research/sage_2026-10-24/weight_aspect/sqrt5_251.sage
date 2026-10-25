# sqrt5_251.sage -- does any Hecke orbit of S_2(Gamma0(251)) (listed golden, but no 2-dim orbit with a_2^2 +- a_2 - 1 = 0)
# have a Hecke field containing sqrt 5?  Hecke field = Q(a_2) when the T_2 charpoly of the orbit is irreducible.
M = ModularSymbols(Gamma0(251), 2, sign=1).cuspidal_subspace().new_subspace()
for A in M.decomposition():
    f = A.hecke_matrix(2).charpoly()
    fa = f.factor()
    if len(fa) == 1 and fa[0][1] == 1:
        K = NumberField(f, 'a')
        print('dim %d  T2 charpoly %s  sqrt5 in Q(a_2): %s' % (A.dimension(), f, (polygen(K)**2 - 5).roots() != []))
    else:
        print('dim %d  T2 charpoly %s (reducible: Hecke field not Q(a_2); not tested)' % (A.dimension(), fa))
