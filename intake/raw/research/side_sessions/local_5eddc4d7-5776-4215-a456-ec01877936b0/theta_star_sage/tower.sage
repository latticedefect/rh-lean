R.<x> = QQ[]
for P in [23, 67, 107, 167, 191, 199]:
    M = ModularSymbols(P, 2, sign=1).cuspidal_subspace().new_subspace()
    A = [B for B in M.decomposition() if R(B.q_eigenform(3,'a')[2].minpoly()) == x^2 + x - 1][0]
    f = A.q_eigenform(P + 2, 'a'); K = f[2].parent()
    embs = K.embeddings(RR)
    negs = []; line = []
    for q in prime_range(2, P + 1):
        a = f[q]; N = a.norm(); tr = a.trace()
        if q == P:
            line.append('q=P=%d: a_P=%s (Fricke)' % (q, a)); continue
        angs = [arccos(RR(e(a)) / (2*sqrt(RR(q)))) / RR(pi) for e in embs]
        if N < 0: negs.append(q)
        line.append((q, str(a), int(N), [round(t, 4) for t in angs]))
    print('=== P = %d   golden plane, Fricke(classical w) = %s' % (P, A.atkin_lehner_operator(P).matrix()[0,0]))
    for item in line[:8]: print('   ', item)
    print('    ...', line[-1])
    print('    primes q < P with det T_q = N(a_q) < 0 (phase pi):', negs, '  count', len(negs), 'of', len(prime_range(2, P)))
