"""kform (quick test, not registered): the Q(i) form weilFormK = weilForm + weilFormChi (zeta and L(., chi_{-4})) on even
Legendre modes P_{2j}(w/a) of a level-x window, a = log(x)/2, by the Levy form (exact composite Gauss quadrature, floats):
  A_K(g, h) = (k0 + k0chi) f(0) + int_0^inf rhoK(u) (f(0) - f(u)) du - 2 sum_{m < x} Lambda(m)(1 + chi(m)) m^{-1/2} f(log m),
  k0 = psi(1/4) - log pi, k0chi = psi(3/4) + log 4 - log pi, rhoK(u) = 2e^{-u/2}/(1 - e^{-2u}) + 2e^{-3u/2}/(1 - e^{-2u})
  (Re psi(1/4 + i t/2) and Re psi(3/4 + i t/2) as Levy integrals; the pole term is zeta's, dropped by cosh(w/2)-orthogonality).
Then the two-block test of two_block_n3.py with the K kernel's complement bound (layer cake on the envelope of
EK(t) = k(t) + kchi(t) - sum 2 Lambda(m)(1 + chi(m)) m^{-1/2} cos(t log m)).
Usage (repo root): sage -python kform.py spectrum <x,x,...> <J>
                   sage -python kform.py twoblock <x> <J> <Jlo> [comb]
"""
import sys, time
import numpy as np
import mpmath as mp
from scipy.special import eval_legendre, spherical_jn


def mangoldt(m):
    for p in range(2, m + 1):
        if m % p == 0:
            q = m
            while q % p == 0: q //= p
            return p if q == 1 else 0
    return 0


def chi4(m):
    return 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)


def primes_K(x, comb=1.0):
    out = []
    for m in range(2, int(np.ceil(x))):
        if m < x and mangoldt(m) and (1 + chi4(m)) != 0:
            out.append((m, comb * np.log(mangoldt(m)) * (1 + chi4(m)) / np.sqrt(m)))
    return out


def matrices(x, J, comb=1.0):
    a = np.log(x) / 2
    gx, gw = np.polynomial.legendre.leggauss(256)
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

    k0 = float(mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi))
    k0c = float(mp.re(mp.digamma(mp.mpf(3) / 4)) + mp.log(4) - mp.log(mp.pi))
    rho = lambda u: (2 * np.exp(-u / 2) + 2 * np.exp(-1.5 * u)) / (-np.expm1(-2 * u))
    tail = sum(2 * np.exp(-(2 * j + 0.5) * 2 * a) / (2 * j + 0.5) + 2 * np.exp(-(2 * j + 1.5) * 2 * a) / (2 * j + 1.5)
               for j in range(400))
    F0 = Fmat(0.0)
    A = (k0 + k0c + tail) * F0
    xs = a * ux + a; ws = a * uw            # u on [0, 2a]
    for u, wq in zip(xs, ws):
        A += wq * rho(u) * (F0 - Fmat(u))
    for m, cm in primes_K(x, comb):
        A -= 2 * cm * Fmat(np.log(m))
    xp, wp = a * gx, a * gw
    c = (basis(xp) * wp) @ np.cosh(xp / 2)
    d = np.sqrt(np.diag(F0))
    return a, A / np.outer(d, d), c / d, np.max(np.abs(F0 - np.diag(np.diag(F0))))


def cmin(M, c, k=1):
    n = len(c); Z, _ = np.linalg.qr(np.column_stack([c, np.eye(n)])); Z = Z[:, 1:n]
    return np.linalg.eigvalsh(Z.T @ M @ Z)[:k]


def EK_envelope(x, Tmax=4000.0, h=0.02, comb=1.0):
    mp.mp.dps = 20
    grid = np.arange(0, Tmax + h / 2, h)
    coarse = grid[::10]
    kv = np.array([float(mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)
                         + mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * mp.mpf(t) / 2)) + mp.log(4) - mp.log(mp.pi)) for t in coarse])
    kf = np.interp(grid, coarse, kv)
    E = kf - sum(2 * cm * np.cos(grid * np.log(m)) for m, cm in primes_K(x, comb))
    Kt = np.minimum.accumulate(E[::-1])[::-1]
    C = sum(2 * abs(cm) for m, cm in primes_K(x, comb))
    Kt = np.minimum(Kt, kf[-1] - C)
    return grid, Kt


def mu_layer(x, a, NS, comb=1.0):
    grid, Kt = EK_envelope(x, comb=comb)
    xs, ws = np.polynomial.legendre.leggauss(6)
    def tN(N, tau):
        z = a * tau; jmax = max(N, int((z + 80) / 2) + 1); js = np.arange(N, jmax + 1)
        return float(np.sum(2 * a * (4 * js + 1) * spherical_jn(2 * js, z) ** 2))
    out = {}
    for N in NS:
        acc, i, eps = 0.0, 0, [0.0]
        while acc < 1.0 and i < len(grid) - 1:
            t0, t1 = grid[i], grid[i + 1]
            acc += sum(wq * tN(N, (t0 + t1) / 2 + (t1 - t0) / 2 * xq) for xq, wq in zip(xs, ws)) * (t1 - t0) / 2 / np.pi
            eps.append(acc); i += 1
        eps = np.array(eps); n = len(eps)
        out[N] = float(Kt[0] + np.sum(np.maximum(0, 1 - eps[1:]) * np.diff(Kt[:n])))
    return out


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "spectrum":
        J = int(sys.argv[3])
        for x in [float(t) for t in sys.argv[2].split(",")]:
            t0 = time.time()
            a, A, c, off = matrices(x, J)
            ev = cmin(A, c, 4)
            print(f"x={x:g} J={J}: K-primes {[m for m, _ in primes_K(x)]}, lowest photon-free " +
                  ", ".join(f"{e:.6e}" for e in ev) + f"  (gram offdiag {off:.1e}, {time.time()-t0:.0f}s)", flush=True)
    elif cmd == "twoblock":
        x, J, Jlo = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        comb = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
        a, A, c, _ = matrices(x, J, comb)
        print(f"x={x:g} J={J} comb={comb}: photon-free min on V_J {cmin(A, c)[0]:.6e}", flush=True)
        NS = [6, 8, 10, 12, 16, 20, 24, 30, 40, 50, 60]
        mu = mu_layer(x, a, NS, comb)
        print("| N | lam0 (Q_V, best kappa) | gamma(J) | gamma(Jlo) | mu (layer cake, K envelope) | gamma/mu |")
        for N in NS:
            if N >= Jlo: continue
            best = None
            for kap in [1e1, 1e2, 1e3, 1e4]:
                g = {}
                lam0 = None
                for Jp in (J, Jlo):
                    Q = A[:Jp, :Jp] + kap * np.outer(c[:Jp], c[:Jp])
                    QV, QVH = Q[:N, :N], Q[:N, N:]
                    ev, U = np.linalg.eigh(QV)
                    if ev[0] <= 0: g = None; break
                    M = (U @ np.diag(ev ** -0.5) @ U.T) @ QVH
                    g[Jp] = float(np.linalg.norm(M, 2) ** 2); lam0 = float(ev[0]) if Jp == J else lam0
                if g is None: continue
                if best is None or g[J] < best[1][J]: best = (kap, g, lam0)
            if best is None:
                print(f"| {N} | Q_V not > 0 | | | {mu[N]:.4f} | |"); continue
            kap, g, lam0 = best
            print(f"| {N} | {lam0:.4e} (k={kap:.0e}) | {g[J]:.4f} | {g[Jlo]:.4f} | {mu[N]:.4f} | {g[J]/mu[N] if mu[N] > 0 else float('inf'):.3f} |", flush=True)
