# Quick test (not a receipt): von Koch over number fields. Run: sage nf_von_koch.sage
# (1) a(n) log n = sum_{d|n} Lambda_K(d) a(n/d) for n <= 300; (2) log N(lcm of ideals of norm <= x) = psi_K(x) for small x
# (brute force over all ideals); (3) quadratic K: psi_K(x) = psi(x) + psi(x, chi_D); (4) |psi_K(x) - x| / (sqrt x log^2 x).
R = RealField(60)
x = polygen(QQ)
fields = [("Q(i)", x^2 + 1), ("Q(sqrt5)", x^2 - x - 1), ("Q(sqrt-3)", x^2 + x + 1), ("Q(cbrt2)", x^3 - 2)]
X = 10**6
for name, f in fields:
    K.<a> = NumberField(f)
    D = K.discriminant()
    # Lambda_K on prime powers of norm <= X
    lam = {}
    for p in primes(X + 1):
        for P in K.primes_above(p):
            q = P.norm()
            m = q
            while m <= X:
                lam[m] = lam.get(m, 0) + R(log(q))
                m *= q
    def LamK(n): return lam.get(n, R(0))
    # (1) convolution identity with ideal counts
    N1 = 300
    A = [0] * (N1 + 1)
    for n, ids in enumerate(K.ideals_of_bdd_norm(N1).items()):
        pass
    cnt = K.ideals_of_bdd_norm(N1)
    for n in range(1, N1 + 1):
        A[n] = len(cnt.get(n, []))
    err1 = max(abs(A[n] * R(log(n)) - sum(LamK(d) * A[n // d] for d in divisors(n))) for n in range(1, N1 + 1))
    # (2) lcm of all ideals of norm <= x, x = 2..60, brute force
    err2 = 0
    for xx in [2, 5, 12, 30, 60]:
        ideals = [I for n in range(1, xx + 1) for I in cnt.get(n, [])]
        L = ideals[0]
        for I in ideals[1:]:
            L = L.intersection(I)
        psi = sum(LamK(n) for n in range(1, xx + 1))
        err2 = max(err2, abs(R(log(L.norm())) - psi))
    # (3) quadratic: psi_K = psi + psi_chi
    err3 = None
    if K.degree() == 2:
        chi = kronecker_character(D)
        lamQ = {}
        for p in primes(X + 1):
            m = p
            while m <= X:
                lamQ[m] = R(log(p)); m *= p
        pts = [10**3, 10**4, 10**5, 10**6]
        err3 = 0
        tot = R(0); totQ = R(0)
        keys = sorted(set(lam) | set(lamQ))
        for m in keys:
            pass
        for xx in pts:
            sK = sum(v for m, v in lam.items() if m <= xx)
            sQ = sum(v * (1 + chi(m)) for m, v in lamQ.items() if m <= xx)
            err3 = max(err3, abs(sK - sQ))
    # (4) ratio along x = 10^3 .. 10^6
    keys = sorted(lam)
    s = R(0); worst = R(0); worst_tail = R(0); j = 0
    for m in keys:
        s += lam[m]
        for xx in (m, ):
            r = abs(s - xx) / (sqrt(R(xx)) * log(R(xx)) ** 2) if xx >= 3 else R(0)
            worst = max(worst, r)
            if xx >= 10**5: worst_tail = max(worst_tail, r)
    print(f"{name}: disc {D}; (1) max |a(n)log n - sum| (n<=300) = {float(err1):.2e}; (2) max |log N(lcm) - psi_K| (x<=60) = {float(err2):.2e};"
          f" (3) max |psi_K - psi - psi_chi| = {err3 if err3 is None else float(err3):.2e}" if err3 is not None else
          f"{name}: disc {D}; (1) {float(err1):.2e}; (2) {float(err2):.2e}; (3) n/a")
    print(f"    (4) psi_K(10^6) = {float(s):.1f}; max |psi_K(x)-x|/(sqrt x log^2 x) on jumps: all x>=3 {float(worst):.4f}, x>=10^5 {float(worst_tail):.5f}")
