from sage.all import *
R = PolynomialRing(QQ,'x'); x = R.gen()
gold = x**2 + x - 1
hits = []
for p in prime_range(11, 400):
    M = ModularSymbols(p, 2, sign=1).cuspidal_subspace()
    if M.dimension()==0: continue
    P = M.hecke_polynomial(2)
    if P % gold == 0:
        W = M.atkin_lehner_operator(p).matrix()
        gplus = (W - 1).kernel().dimension()
        # sign on golden part
        G = (M.hecke_operator(2).matrix().charpoly().parent()(gold))
        Kg = M.hecke_operator(2).matrix().apply_map(lambda t:t)  # placeholder
        hits.append((p, p%12, M.dimension(), gplus))
print("primes p<400, x^2+x-1 | a_2 charpoly on S_2(p); (p, p mod 12, genus, genus of X0(p)+):")
print(hits)
for N in [23,167]:
    M = ModularSymbols(N,2,sign=1).cuspidal_subspace()
    for A in M.decomposition():
        print(N, "orbit dim", A.dimension(), "a2 poly", A.hecke_polynomial(2).factor(), "w_N", A.atkin_lehner_operator(N).matrix()[0,0])
