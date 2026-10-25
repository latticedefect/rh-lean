# Step A: the throat measure's Jacobi matrix is exact.
# nu = spectral measure of the dilation generator at xi: int e^{ixs} dnu(s) = 1/sqrt(cosh x).
# Moments m_{2k} = (-1)^k (2k)! [x^{2k}] cosh(x)^{-1/2}; odd moments vanish.
# Monic orthogonal polynomials in exact rationals; check beta_n = n(n - 1/2).
from sage.all import QQ, PowerSeriesRing, factorial, PolynomialRing

K = 60
R = PowerSeriesRing(QQ, 'x', default_prec=2 * K + 4)
x = R.gen()
ch = sum(x ** (2 * j) / factorial(2 * j) for j in range(K + 2)).add_bigoh(2 * K + 4)
f = 1 / ch.sqrt()
mom = {}
for k in range(2 * K + 2):
    mom[k] = 0 if k % 2 else (-1) ** (k // 2) * factorial(k) * f[k]

P = PolynomialRing(QQ, 's')
s = P.gen()
L = lambda p: sum(c * mom[i] for i, c in enumerate(p.list()))

p_prev, p = P(0), P(1)
norms = [L(p * p)]
ok = True
for n in range(K):
    alpha = L(s * p * p) / L(p * p)
    beta = 0 if n == 0 else L(p * p) / L(p_prev * p_prev)
    if n >= 1:
        exact = QQ(n) * (n - QQ(1) / 2)
        if beta != exact or alpha != 0:
            ok = False
            print("mismatch at n =", n, beta, exact, alpha)
    p_prev, p = p, s * p - alpha * p - beta * p_prev
print("m0, m2, m4 =", mom[0], mom[2], mom[4])
print("alpha_n = 0 and beta_n = n(n-1/2) exactly for n = 1..%d:" % (K - 1), ok)
