# Quick test of the paper's numbers that touch zeta (pp. 5, 6, 16, 21, 24). Run: sage numbers.sage
R = RealField(120)
C = ComplexField(120)

# p.21: real zero w* of zeta_SS(w) = zeta(w) + M_2(w), M_2(w) = sum_{d>=1} (2^d - 1)^(-w)
def M2(w, D=400):
    return sum((R(2)**d - 1)**(-w) for d in range(1, D + 1))
def zSS(w):
    return zeta(R(w)) + M2(R(w))
wstar = find_root(lambda w: zSS(w), 0.5, 0.8)
print("p.21 w* (paper 0.6436574201461126...):", R(wstar), " zeta_SS(w*) =", zSS(wstar))
print("     V(w*) = 2^-w zeta(w) =", R(2)**(-R(wstar)) * zeta(R(wstar)))

# p.16: zero ratios
g = [C(zeta_zeros()[i]) if False else None for i in range(0)]
import mpmath
mpmath.mp.dps = 30
g1, g2, g3 = [R(mpmath.zetazero(k).imag) for k in (1, 2, 3)]
print("p.16 g1/g2 (paper 0.672376):", g1 / g2, " g2/g3 (paper 0.840516):", g2 / g3,
      " (g3-g1)/(g3-g2) (paper 2.726655):", (g3 - g1) / (g3 - g2))
print("     pi^4/(30 zeta(3)) (paper 2.701178):", R(pi)**4 / (30 * zeta(R(3))))

# p.5 / p.6: Molien limit and the S^3/I* volume
q = var('q')
H = (1 + q**30) / ((1 - q**12) * (1 - q**20))
print("p.6  lim (1-q)^2 H(q) (paper 1/120):", limit((1 - q)**2 * H, q=1))
print("p.5  2 pi^2/120 == zeta(2)/10:", bool(2 * pi**2 / 120 == zeta(2) / 10))

# p.21: the transfer test on the completed object X(w, z) = xi(w+z) xi(w-z) at w = 2
rho1 = C(R(1) / 2, g1)
xi = lambda s: s * (s - 1) / 2 * C(pi)**(-s / 2) * gamma(s / 2) * zeta(s)
z0 = rho1 - 2
print("p.21 X(2, z0) at z0 = rho1 - 2 =", z0, ": |xi(2+z0) xi(2-z0)| =", abs(xi(2 + z0) * xi(2 - z0)), " Re z0 =", z0.real())

# p.24: survivors of the D_B test on 0..10^6 and the record minimum E_n
for B, D in [(2, 2), (5, 60), (9, 2520), (13, 360360), (16, 720720), (17, 12252240)]:
    assert lcm(range(1, B + 1)) == D
    print("p.24 B =", B, " D_B =", D, " survivors in [0,10^6]:", 10**6 // D + 1)
P = primes_first_n(200)
def E(n):
    f = dict(factor(n))
    s = sum(R(2)**(-(j + 1) - f.get(p, 0)) for j, p in enumerate(P))
    return s + R(2)**(-len(P))  # tail of sum_j 2^-j beyond the listed primes (their valuations are 0 for n <= 10^6)
best, rec = None, []
for n in range(1, 10**6 + 1):
    e = E(n)
    if best is None or e < best:
        best = e; rec.append(n)
print("p.24 record minima count (paper 25):", len(rec), " last:", rec[-1], " E/E* =", best, " 19/128 =", R(19) / 128)
