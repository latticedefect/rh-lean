# Which Z[omega] families keep their squarefree part with Moebius-like values?
# Families from Tom's Brandt/A2 material:
#   (1) A2 lattice theta: r_A2(n) = 6 sum_{d|n} chi_{-3}(d)              (Eisenstein, positive)
#   (2) j=0 CM curves y^2 = x^3 + D: Frobenius = Jacobi sum (Hecke character), twisted by sextic symbols
#   (3) bare cubic Gauss sums g(chi_c) over moduli c (Patterson's theta = OpenAI's probe)
# Tests: (a) the local sign: gamma(pi)^3 vs angle(pi) at primes -> the Moebius source;
#        (b) composite c = pi1*pi2: gamma(c)^3 vs mu(c) angle(c) (twisted multiplicativity);
#        (c) family averages over twists D of each family's coefficient at squarefree c.
import cmath, math
K.<w> = NumberField(x^2 + x + 1)
O = K.ring_of_integers()
sqrtm3 = 1 + 2*w                       # sqrt(-3)
CC_ = ComplexField(60)
emb = K.embeddings(CC_)[0]
if imag_part(emb(w)) < 0: emb = K.embeddings(CC_)[1]

def primary(pi):
    for u in [1, -1, w, -w, w^2, -w^2]:
        q = u * pi
        a, b = q[0], q[1]            # q = a + b w
        if (a % 3 == 2) and (b % 3 == 0):   # primary: q == 2 mod 3
            return q
    raise ValueError

_RF = {}
def resfield(pi):
    if pi not in _RF: _RF[pi] = K.residue_field(K.ideal(pi))
    return _RF[pi]
def cubic_symbol(xint, pi, p):
    # (x/pi)_3 for rational integer x, split prime pi of norm p: x^((p-1)/3) mod pi in {1, w, w^2}
    F = resfield(pi); r = F(xint) ** ((p - 1) // 3)
    for k, z in enumerate([K(1), w, w^2]):
        if F(z) == r: return k
    return None

def gauss(c_factors):
    # c = product of distinct split primary primes; O/c ~ Z/N; chi_c = prod chi_pi; psi(x) = e(Tr(x/(c sqrt-3)))
    c = prod(c_factors); N = ZZ(c.norm())
    tr = CC_( (1 / (c * sqrtm3)).trace() )
    syms = {}
    tot = CC_(0)
    zeta3 = [CC_(1), CC_(emb(w)), CC_(emb(w))**2]
    for xi in range(1, N):
        if gcd(xi, N) != 1: continue
        k = sum(cubic_symbol(xi, pi, ZZ(pi.norm())) for pi in c_factors) % 3
        tot += zeta3[k] * CC_(exp(2 * pi_const * I * tr * xi)) if False else zeta3[k] * CC_(cmath.exp(2j * math.pi * float(tr.real()) * xi))
    return tot, N, c
pi_const = RR(pi)

ps = [p for p in prime_range(7, 120) if p % 3 == 1]
prim = {}
for p in ps:
    P = K.ideal(p).factor()[0][0]
    prim[p] = primary(P.gens_reduced()[0])

def angle(z):
    v = CC_(emb(z)); return v / abs(v)

print("(a) primes: gamma^3 / angle(pi)  [Moebius source: should be one fixed constant = mu(p) * unit]")
vals = []
for p in ps[:10]:
    g, N, c = gauss([prim[p]])
    gam = g / sqrt(N)
    ratio = gam ** 3 / angle(c)
    vals.append(ratio)
    print(f"   p={p:3d}  |g|^2/N={float(abs(g)**2/N):.6f}   gamma^3/angle = {complex(ratio):.4f}")

print("(b) composite c = pi1 pi2: gamma(c)^3 / angle(c)  [mu(c) = +1 for two primes]")
pairs = [(ps[0], ps[1]), (ps[0], ps[2]), (ps[1], ps[3]), (ps[2], ps[4])]
for p1, p2 in pairs:
    g, N, c = gauss([prim[p1], prim[p2]])
    gam = g / sqrt(N)
    print(f"   c=pi_{p1}*pi_{p2} (N={N})  |g|^2/N={float(abs(g)**2/N):.4f}  gamma^3/angle = {complex(gam**3/angle(c)):.4f}")

print("(c) family averages at a squarefree index (prime pi), over sextic twists D (primary, small norm)")
Ds = [d for d in [primary(K.ideal(q).factor()[0][0].gens_reduced()[0]) for q in prime_range(5, 400) if q % 3 == 1]][:60]
for p in ps[:4]:
    pi = prim[p]; F = resfield(pi)
    # sextic symbol (D/pi)_6 = D^((p-1)/6) mod pi
    six = [F(d) ** ((p - 1) // 6) for d in Ds if d.norm() % p != 0]
    roots = {F(1): 0}
    z6 = None
    for t in range(1, p):
        if F(t) ** 6 == 1 and F(t) ** 3 != 1 and F(t) ** 2 != 1: z6 = F(t); break
    avg = sum(cmath.exp(2j * math.pi * next(k for k in range(6) if z6 ** k == s) / 6) for s in six) / len(six)
    print(f"   p={p:3d}: CM-twist family E_D[(D/pi)_6] = {avg:.3f}   (Hecke-character family: -> 0)")
print("(1) A2 theta coefficients r_A2(p)/6 at split p are 1 + chi_{-3}(p) = 2 > 0: no sign, no Moebius.")
