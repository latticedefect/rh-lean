# Quick test: binary QR codes at p = +-1 mod 8, minimum distance against sqrt(p); size-window check; Gauss sums; incomplete sums.
import sys, time
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 170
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
print("p  p%8  dim  d  d_ext  sqrt(p)  d/sqrt(p)  d^2>=p  d^2-d+1>=p  lo(0.1) hi(0.1) inwin(0.1)  lo(0.25) hi(0.25) inwin(0.25)  |G|^2  G^2=chi(-1)p  maxPV  sqrt(p)log p  t_s")
for p in prime_range(3, PMAX + 1):
    if p % 8 not in (1, 7): continue
    t = time.time()
    C, g = qr_code(p)
    d = C.minimum_distance()
    # extended code: append parity bit
    Gm = C.generator_matrix()
    Ge = matrix(GF(2), [list(r) + [sum(r)] for r in Gm.rows()])
    de = LinearCode(Ge).minimum_distance()
    sp = RR(p).sqrt()
    def win(eps):
        lo = RR(p)^(0.5 - eps); hi = RR(p)^(0.5 + eps/2)
        return lo, hi, (lo <= d <= hi)
    l1, h1, w1 = win(0.1); l2, h2, w2 = win(0.25)
    # Gauss sum of the quadratic character
    zeta = exp(2*pi*I/p)
    Gs = sum(kronecker(n, p) * CC(exp(2*CC(pi)*CC(I)*n/p)) for n in range(1, p))
    chim1 = kronecker(-1, p)
    G2ok = abs(Gs^2 - chim1*p) < 1e-6
    s = 0; mx = 0
    for n in range(1, p):
        s += kronecker(n, p); mx = max(mx, abs(s))
    print(p, p % 8, C.dimension(), d, de, "%.3f" % sp, "%.3f" % (d/sp), d^2 >= p, (d^2 - d + 1 >= p) if p % 8 == 7 else "-",
          "%.2f" % l1, "%.2f" % h1, w1, "%.2f" % l2, "%.2f" % h2, w2,
          "%.4f" % abs(Gs)^2, G2ok, mx, "%.2f" % (sp*log(RR(p))), "%.1f" % (time.time() - t))
    sys.stdout.flush()
