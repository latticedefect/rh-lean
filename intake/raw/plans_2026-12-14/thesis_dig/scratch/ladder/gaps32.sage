# Rank 32: Ikeda-shape modes Delta_{w-1}[32-w] + [1] + [2w-33] (w = 18..30) and Delta_15[16] (w = 16).
# gap at p: [32-w]_p (1 + p^{w-1} - a_f(p)); for 2-dim S_w take the norm over the two conjugate eigenforms.
mass_num = 4890529010450384254108570593011950899382291953107314413193123
mp = [q for q,e in factor(mass_num)]
print("rank-32 mass numerator primes:", mp)
def br(k,p): return sum(p**i for i in range(k))
for p in (2,3):
    print("p =", p)
    for w in range(16, 32, 2):
        k = 32 - w
        S = CuspForms(1, w)
        if S.dimension() == 0: continue
        for f in S.newforms('a'):
            a = f[p]
            g = br(k,p) * (1 + p**(w-1) - a)
            n = g.norm() if hasattr(g,'norm') else g
            n = ZZ(n)
            print("  w=%2d k=%2d dim=%d  Norm(gap)=%s  mass primes dividing: %s" % (w, k, S.dimension(), factor(n), [q for q in mp if n % q == 0]))
    # degree-1 mode Sym2(f16)+[29]
    a = CuspForms(1,16).newforms('a')[0][p]
    g = (1 + p**15 - a)*(1 + p**15 + a)
    print("  Sym2 f16 + [29]: gap =", factor(g))
