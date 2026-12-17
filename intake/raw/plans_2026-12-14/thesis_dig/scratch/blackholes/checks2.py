from sage.all import *
import mpmath as mp
mp.mp.dps = 30
print("== outer branch of the averaged Witten index (rho > 1/sqrt q) vs quadrature")
for qq, rr in [(2, 0.9), (3, 0.9), (7, 0.5), (11, 0.9), (2, 1.0), (3, 1.4)]:
    r = mp.mpf(1)/qq
    f = lambda t: mp.log(1 - 2*mp.sqrt(qq)*mp.cos(t)*rr + qq*rr**2) * 2/mp.pi*mp.sin(t)**2*(1 + r)/(1 - 2*r*mp.cos(2*t) + r**2)
    lhs = mp.quad(f, [0, mp.pi])
    out = mp.log(qq*rr**2) - (qq - 1)/mp.mpf(2)*mp.log(1 - 1/(qq**2*mp.mpf(rr)**2))
    print(f"  q={qq} rho={rr}: quad {mp.nstr(lhs, 15)}  formula {mp.nstr(out, 15)}")
print("== 5D Myers-Perry (two spins a,b): (r^2+a^2)(r^2+b^2) - mu r^2 in x = r^2")
x, a, b, mu = var('x a b mu')
p = expand((x + a**2)*(x + b**2) - mu*x)
print("  ", p, " = x^2 - (mu - a^2 - b^2) x + (a b)^2 :", bool(p == x**2 - (mu - a**2 - b**2)*x + (a*b)**2))
print("  discriminant (Ramanujan) <-> extremality:", factor((mu - a**2 - b**2)**2 - 4*a**2*b**2))
print("== 25/27 from q = 2 objects (numerology check)", QQ(5**2)/3**3, "= (q^2+1)^2/(q+1)^3 at q=2")
print("== one-prime charged gas: sum alpha^m beta^n rho^(m+n) at photon (alpha,beta)=(q,1), q=3")
for rr in [0.2, 0.3, 0.33, 0.334]:
    s = mp.nsum(lambda m, n: 3**m * rr**(m+n), [0, mp.inf], [0, mp.inf]) if 3*rr < 1 else mp.inf
    print(f"  rho={rr}: gas {mp.nstr(s,12)}  1/W {mp.nstr(1/(1 - 4*rr + 3*rr**2),12)}")
