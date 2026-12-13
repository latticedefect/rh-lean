# Quick test (2026-12-13) of the Sage/PARI calls before compute/sage/phase_independence_lindep was written and run.
from sage.all import RealField, pari, QuadraticField, ZZ, QQbar, sqrt, prime_divisors, squarefree_part, ceil
data = [(20, 4), (90, 9), (-90, 5), (252, 11), (-220, 19)]
for digits in [300, 600]:
    bits = int(digits * 3.33) + 32
    R = RealField(bits)
    th = [(R(a) / (2 * R(N) ** (R(5) / 2))).arccos() for a, N in data]
    pari.set_real_precision(digits)
    v = pari([R.pi()] + th)
    rel = v.lindep()
    rel = [ZZ(x) for x in rel]
    R2 = RealField(bits * 2)
    th2 = [(R2(a) / (2 * R2(N) ** (R2(5) / 2))).arccos() for a, N in data]
    res = rel[0] * R2.pi() + sum(n * t for n, t in zip(rel[1:], th2))
    print(digits, "max|n| =", max(abs(x) for x in rel), "log10 max:", R(max(abs(x) for x in rel)).log10().n(20), "residual at 2x:", res.abs().log10().n(20))
    print(" degrees:", [ (t * 180 / R.pi()).n(30) for t in th])
for a, N in data:
    b = a // 2; D = N ** 5 - b * b
    K = QuadraticField(-D, 'w'); w = K.gen()
    beta = b + w
    print(a, N, "D =", D, "sqfree", squarefree_part(-D), "disc", K.discriminant(), "norm ok", beta.norm() == N ** 5)
    ratio = beta / beta.conjugate()
    print("  root of unity?", ratio.multiplicative_order())
    p = prime_divisors(N)[0]
    for P, e in K.ideal(p).factor():
        print("  prime above", p, P, "e", e, "v(beta) =", beta.valuation(P), "v(conj) =", beta.conjugate().valuation(P), "v(ratio) =", ratio.valuation(P))
