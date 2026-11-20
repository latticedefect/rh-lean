"""Quick test (not a receipt): the size of the level-5 band block from 265's own conditions, x = 5.
mu = k(T) - 2S, S = sum_{n<=5} Lambda(n)/sqrt n (teeth 2, 3, 4, 5); a = log(5)/2.
hJ: (T a)^2 <= (2J+1)(2J+2)/2; eps_c = sqrt(2a) 2 (T a)^{2J}/(2J)!; Mbar = max(k(T) - k(0), 4S);
C ~ T sqrt(2a) eps_c Mbar / pi (+ the cosh part, negligible); hS: C^2 <= lam (mu - delta).
For each T: mu, the smallest J with hJ, and the smallest J with C^2 <= lam mu for lam = 1e-13, 1e-16, 1e-20.
Level 4 (x = 4, T = 130) printed as the control: the record's J = 150 with lam_cert 3.3e-13."""
from mpmath import mp, mpf, log, sqrt, psi, pi, factorial, loggamma, exp
mp.dps = 40
def lam_(n):
    for p in (2, 3, 5, 7):
        k = 0; m = n
        while m % p == 0: m //= p; k += 1
        if m == 1 and k: return log(p)
    return 0
def row(x, T):
    a = log(x) / 2
    S = sum(lam_(n) / sqrt(n) for n in range(2, int(x) + 1))
    k = lambda t: psi(0, mpf(1) / 4 + 1j * mpf(t) / 2).real - log(pi)
    mu = k(T) - 2 * S
    Mbar = max(k(T) - k(0), 4 * S)
    J_hJ = next(J for J in range(1, 10**5) if (T * a) ** 2 <= (2 * J + 1) * (2 * J + 2) / 2)
    out = []
    for lam in (mpf('1e-13'), mpf('1e-16'), mpf('1e-20')):
        J = J_hJ
        while True:
            leps = log(sqrt(2 * a) * 2) + 2 * J * log(T * a) - loggamma(2 * J + 1)
            C = T * sqrt(2 * a) * exp(leps) * Mbar / pi
            if mu > 0 and C ** 2 <= lam * mu: break
            J += 1
            if J > 5000: J = None; break
        out.append(J)
    return float(mu), J_hJ, out
print("x = 4 control:", "T = 130", row(4, 130))
for T in (505, 520, 560, 600, 700, 800):
    mu, jh, js = row(5, T)
    print(f"x = 5, T = {T}: mu = {mu:.4f}, J for hJ = {jh}, J for hS at lam 1e-13 / 1e-16 / 1e-20 = {js}")
