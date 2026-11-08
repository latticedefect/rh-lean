# supersingular j in F_p (Hasse invariant) and B2 = Phi2 multiplicities, for the Monster primes 3..23 (l = 2 needs p != 2)
def polymul(a, b, p):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] = (r[i+j] + x*y) % p
    return r
def hasse(a, b, p):
    f = [b % p, a % p, 0, 1]; g = [1]
    for _ in range((p-1)//2): g = polymul(g, f, p)
    return g[p-1] % p if len(g) > p-1 else 0
def ssj(p):
    js = set()
    for a in range(p):
        for b in range(p):
            d = (4*a**3 + 27*b*b) % p
            if d == 0: continue
            if hasse(a, b, p) == 0:
                js.add((1728 * 4 * a**3 * pow(d, -1, p)) % p)
    return sorted(js)
def phi2c(a, p):
    c2 = (-a*a + 1488*a - 162000) % p
    c1 = (1488*a*a + 40773375*a + 8748000000) % p
    c0 = (a**3 - 162000*a*a + 8748000000*a - 157464000000000) % p
    return [c0, c1, c2, 1]
def mult(poly, y, p):
    m = 0
    while len(poly) > 1:
        val = 0
        for c in reversed(poly): val = (val*y + c) % p
        if val: break
        m += 1; n = len(poly)-1; q = [0]*n; acc = 0
        for i in range(n, 0, -1):
            acc = (acc*y + poly[i]) % p; q[i-1] = acc
        poly = q
    return m
for p in [3, 5, 7, 11, 13, 17, 19, 23]:
    js = ssj(p)
    B = [[mult(phi2c(a, p), y, p) for y in js] for a in js]
    print(p, "ss j:", js, "B2:", B, "row sums:", [sum(r) for r in B])
