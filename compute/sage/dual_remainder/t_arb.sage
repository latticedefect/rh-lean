import time
C = ComplexBallField(256)
P = PolynomialRing(C, 'z')
for M in (2**12, 2**15, 2**17):
    import random
    random.seed(int(1))
    coeffs = [C(1)] + [C(random.uniform(-1,1)*0.9**0) for _ in range(M-1)]
    f = P(coeffs)
    t = time.time(); g = f._log_series(M); t1 = time.time()-t
    print(M, 'log_series %.2fs' % t1, g[M-1].rad(), g[M-1].mid().abs().log())
    t = time.time(); h = f._mul_trunc_(f, M); print(' mul %.2fs' % (time.time()-t))
