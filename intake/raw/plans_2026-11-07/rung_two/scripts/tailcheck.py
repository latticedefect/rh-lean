# Band energy below tau = 45 of the normalised even Legendre functions beyond degree 62 (the part the N = 32 basis leaves out).
# For r orthogonal to all polynomials of degree <= 62:  (1/pi) int_0^45 rhat^2 <= |r|^2 * sum_{n >= 64, even} e_n,
# e_n = (1/pi) int_0^45 phat_n^2 / G_n, phat_n = 2a (-1)^{n/2} j_n(a tau), G_n = 2a/(2n+1)  (Cauchy-Schwarz over the expansion).
from mpmath import mp, mpf, sqrt, pi, besselj, log, quad
mp.dps = 30
a = log(3)/2
def jn(n, x): return sqrt(pi/(2*x))*besselj(n + mpf(1)/2, x)
tot = mpf(0)
for n in range(64, 202, 2):
    e = quad(lambda t: (2*a*jn(n, a*t))**2, [0, 15, 30, 45])/pi/(2*a/(2*n + 1))
    tot += e
    if n in (64, 70, 80, 100, 150, 200): print("n=%-4d e_n = %s" % (n, mp.nstr(e, 5)))
print("sum_{n=64..200} e_n =", mp.nstr(tot, 5))
