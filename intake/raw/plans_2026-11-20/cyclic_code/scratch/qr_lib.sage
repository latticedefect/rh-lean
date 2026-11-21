R.<X> = GF(2)[]
def qr_code(p):
    o = Mod(2, p).multiplicative_order()
    F.<z> = GF(2^o)
    a = z^((2^o - 1)//p)
    Q = [r for r in range(1, p) if kronecker(r, p) == 1]
    S.<Y> = F[]
    g = prod(Y - a^r for r in Q)
    g = R([c.polynomial()[0] if c.polynomial().degree() <= 0 else None for c in g.list()])
    return codes.CyclicCode(generator_pol=g, length=p), g
