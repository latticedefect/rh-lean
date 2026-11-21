"""Quick test (THERMAL.md section A): positivity of the thermal kernels.
 (1) K(u-v) = sech(u-v)^(2h): min eigenvalue of Gram matrices on random points, and the spectral density
     int sech(u)^(2h) cos(w u) du against 2^(2h-1) |Gamma(h + i w/2)|^2 / Gamma(2h).
 (2) K(u+v) on u, v > 0 (Osterwalder-Schrader reflection): 2x2 determinants and min eigenvalues of larger Hankel Grams.
 (3) k(tau) = Re psi(1/4 + i tau/2) - log pi = 2 theta'(tau): its value at 0 and its zero tau0.
Usage: sage -python <this>
"""
import random
import mpmath as mp
mp.mp.dps = 30
random.seed(20261121)
sech = lambda u: 1 / mp.cosh(u)
for h in [mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(1)]:
    K = lambda u: sech(u) ** (2 * h)
    worst = mp.inf
    for trial in range(200):
        n = random.choice([2, 3, 5, 8, 12])
        pts = [mp.mpf(random.uniform(-4, 4)) for _ in range(n)]
        M = mp.matrix(n, n)
        for i in range(n):
            for j in range(n): M[i, j] = K(pts[i] - pts[j])
        worst = min(worst, min(mp.eigsy(M, eigvals_only=True)))
    errs = []
    for w in [0, 1, 3, 7]:
        lhs = 2 * mp.quad(lambda u: K(u) * mp.cos(w * u), [0, 5, 20, 60])
        rhs = 2 ** (2 * h - 1) * abs(mp.gamma(h + 1j * mp.mpf(w) / 2)) ** 2 / mp.gamma(2 * h)
        errs.append(float(abs(lhs - rhs)))
    # Hankel
    hk2 = []
    for (a, b) in [(0.1, 1.0), (0.5, 0.6), (1.0, 3.0)]:
        a, b = mp.mpf(a), mp.mpf(b)
        hk2.append(float(K(2 * a) * K(2 * b) - K(a + b) ** 2))
    hmin = mp.inf
    for trial in range(200):
        n = random.choice([2, 3, 5, 8])
        pts = [mp.mpf(random.uniform(0.01, 3)) for _ in range(n)]
        M = mp.matrix(n, n)
        for i in range(n):
            for j in range(n): M[i, j] = K(pts[i] + pts[j])
        ev = sorted(mp.eigsy(M, eigvals_only=True))
        hmin = min(hmin, ev[0] / ev[-1])
    print(f"h={float(h)}: translation Gram min eig over 200 trials {float(worst):.3e}; spectral-density check |lhs-rhs| {max(errs):.1e}; "
          f"Hankel 2x2 det K(2a)K(2b)-K(a+b)^2 at (0.1,1),(0.5,0.6),(1,3): {['%.4e' % v for v in hk2]}; "
          f"Hankel Gram most negative eig/largest over 200 trials {float(hmin):.3e}")
k = lambda t: mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
t0 = mp.findroot(k, 6.3)
print(f"k(0) = {mp.nstr(k(0), 12)}; zero of k (= theta' = 0) at tau0 = {mp.nstr(t0, 12)}; k(1) = {mp.nstr(k(1), 6)}, k(10) = {mp.nstr(k(10), 6)}")
