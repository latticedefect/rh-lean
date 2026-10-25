# golden_a2_all.sage -- golden test by a_2 on the whole new space: does x^2 + x - 1 or x^2 - x - 1 divide the T_2 charpoly of
# S_2(Gamma0(p))^new (any orbit dimension)? Multiplicity and the dimensions of the orbits carrying it.
x = polygen(QQ)
for p in [23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 29, 71, 101, 173, 197, 257, 389, 467, 503]:
    M = ModularSymbols(Gamma0(p), 2, sign=1).cuspidal_subspace().new_subspace()
    hits = []
    for A in M.decomposition():
        cp = A.hecke_matrix(2).charpoly()
        for g in (x^2 + x - 1, x^2 - x - 1):
            m = 0
            while cp % g == 0:
                cp = cp // g; m += 1
            if m: hits.append((str(g), m, int(A.dimension())))
    print('p=%3d  golden factor of T2 charpoly (factor, multiplicity, orbit dim): %s' % (p, hits))
