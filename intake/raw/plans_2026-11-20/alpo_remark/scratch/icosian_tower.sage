# Quick test (Tom: "it's the icosian work is Iwasawa towers"). K_0 = Q(sqrt5), the icosian field; K_n = K_0 . Q_n, Q_n the
# degree-5^n layer of the cyclotomic Z_5-extension of Q (inside Q(zeta_{5^{n+1}})). The icosian algebra (-1,-1)_{K_0} is
# unramified at every finite place, so over K_n ([K_n:Q] = 2*5^n, even, totally real) it stays ramified exactly at the
# infinite places: a tower of totally definite quaternion algebras. Covolume part of Eichler's mass: 2^(1-d) |zeta_{K_n}(-1)|.
# zeta_{K_n}(-1) = prod over the 2*5^n even characters theta of K_n of L(-1, theta) = -B_{2,theta}/2.
# Birch-Tate (Lichtenbaum at s = -1; proved for abelian totally real fields): #K_2(O_{K_n}) = w_2(K_n) |zeta_{K_n}(-1)|,
# w_2(K_n) = 24 * 5^(n+1) (derived in NOTES; n = 0: 120).
for n in range(0, 3):
    N = 5^(n+1)
    G = DirichletGroup(N, CyclotomicField(4 * 5^n))
    chi5 = [c for c in DirichletGroup(5, CyclotomicField(4 * 5^n)) if c.order() == 2][0]
    psis = [c for c in G if (5^n) % c.order() == 0]          # characters of Gal(Q_n/Q): order | 5^n
    assert len(psis) == 5^n
    thetas = [p.primitive_character() for p in psis] + [(p * chi5.extend(N)).primitive_character() for p in psis]
    vals = [-th.bernoulli(2) / 2 for th in thetas]
    z = prod(vals)
    z = QQ(z) if z in QQ else z
    d = 2 * 5^n
    w2 = 24 * 5^(n+1)
    K2 = w2 * abs(z)
    covol = 2^(1 - d) * abs(z)
    print(f"n = {n}: [K_n:Q] = {d}, conductors {sorted(set(th.conductor() for th in thetas))}")
    print(f"   zeta_K(-1) = {factor(z)}   (v_5 = {z.valuation(5)})")
    print(f"   w_2 = {factor(w2)};  w_2 |zeta_K(-1)| = {K2}  integer: {K2 in ZZ};  factored: {factor(K2) if K2 in ZZ else '-'}")
    print(f"   covolume 2^(1-d)|zeta_K(-1)| = {covol}" + ("   (= 1/60 = 1/|A5|: the icosian mass)" if n == 0 else ""))
