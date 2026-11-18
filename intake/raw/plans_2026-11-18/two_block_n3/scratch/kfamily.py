"""kfamily (quick test; Tom: "the gram matrix ... the l functions ... model ... changing with N"): the ghost-photon numbers of
ghost_index.py across the Dedekind zetas zeta * L(., chi_D) of quadratic fields, conductor N = |D|, by level x.
Form (as kform.py, chi_D for chi_{-4}): A_D(g, h) = (k0 + k0chi) f(0) + int (rho + rhochi)(f(0) - f(u)) du
  - 2 sum Lambda(n)(1 + chi_D(n)) n^{-1/2} f(log n);  k0 = psi(1/4) - log pi;
  chi even (D > 0): k0chi = psi(1/4) + log N - log pi, rhochi = 2e^{-u/2}/(1 - e^{-2u});
  chi odd  (D < 0): k0chi = psi(3/4) + log N - log pi, rhochi = 2e^{-3u/2}/(1 - e^{-2u});
  pole vector c: zeta's (L(., chi_D) is entire).  D = -4 reproduces kform.py.
Measured: ghost mu1(A), photon-free minimum, photon energy R = c.A^{-1}c, 1 + 2R, on J even Legendre modes.
Usage: sage -python kfamily.py <J> <x,x,...> <D,D,...>"""
import sys, math
import numpy as np
import mpmath as mp
from scipy.special import eval_legendre


def mangoldt(m):
    for p in range(2, m + 1):
        if m % p == 0:
            q = m
            while q % p == 0: q //= p
            return p if q == 1 else 0
    return 0


def kron(D, p):
    if p == 2:
        return 0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1)
    r = pow(D % p, (p - 1) // 2, p)
    return 0 if r == 0 else (1 if r == 1 else -1)


def chiD(D, n):
    p = mangoldt(n)
    k = round(math.log(n) / math.log(p))
    return kron(D, p) ** k


def matrices(x, J, D):
    a = np.log(x) / 2
    gx, gw = np.polynomial.legendre.leggauss(160)
    ux, uw = np.polynomial.legendre.leggauss(240)
    def basis(w):
        w = np.asarray(w, float); out = np.zeros((J, w.size)); m = np.abs(w) <= a
        for j in range(J): out[j, m] = eval_legendre(2 * j, w[m] / a)
        return out
    def Fmat(u):
        lo, hi = -a, a - u
        if hi <= lo: return np.zeros((J, J))
        x_, w_ = (hi - lo) / 2 * gx + (hi + lo) / 2, (hi - lo) / 2 * gw
        F = (basis(x_) * w_) @ basis(x_ + u).T
        return (F + F.T) / 2
    N = abs(D); odd = D < 0
    k0 = float(mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi))
    k0c = float(mp.re(mp.digamma(mp.mpf(3) / 4 if odd else mp.mpf(1) / 4)) + mp.log(N) - mp.log(mp.pi))
    bc = 1.5 if odd else 0.5
    rho = lambda u: (2 * np.exp(-u / 2) + 2 * np.exp(-bc * u)) / (-np.expm1(-2 * u))
    tail = sum(2 * np.exp(-(2 * j + 0.5) * 2 * a) / (2 * j + 0.5) + 2 * np.exp(-(2 * j + bc) * 2 * a) / (2 * j + bc)
               for j in range(400))
    F0 = Fmat(0.0)
    A = (k0 + k0c + tail) * F0
    for u, wq in zip(a * ux + a, a * uw):
        A += wq * rho(u) * (F0 - Fmat(u))
    for m in range(2, int(np.ceil(x))):
        if m < x and mangoldt(m):
            wgt = np.log(mangoldt(m)) * (1 + chiD(D, m)) / np.sqrt(m)
            if wgt: A -= 2 * wgt * Fmat(np.log(m))
    c = (basis(a * gx) * (a * gw)) @ np.cosh(a * gx / 2)
    d = np.sqrt(np.diag(F0))
    return A / np.outer(d, d), c / d


def numbers(x, J, D):
    A, c = matrices(x, J, D)
    ev = np.linalg.eigvalsh(A)
    R = c @ np.linalg.solve(A, c)
    n = len(c); Z, _ = np.linalg.qr(np.column_stack([c, np.eye(n)])); Z = Z[:, 1:n]
    pf = np.linalg.eigvalsh(Z.T @ A @ Z)[0]
    return ev[0], int(np.sum(ev < 0)), pf, 1 + 2 * R


if __name__ == "__main__":
    J = int(sys.argv[1]); xs = [float(t) for t in sys.argv[2].split(",")]; Ds = [int(t) for t in sys.argv[3].split(",")]
    print("| D | N | parity | x | ghost mu1 | index | photon-free min | 1 + 2R |")
    for D in Ds:
        for x in xs:
            g, idx, pf, r = numbers(x, J, D)
            print(f"| {D} | {abs(D)} | {'odd' if D < 0 else 'even'} | {x:g} | {g:.4f} | {idx} | {pf:.4e} | {r:.4e} |", flush=True)
