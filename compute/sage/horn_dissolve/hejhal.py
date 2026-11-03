"""Hejhal's algorithm for the Maass cusp forms of PSL2(Z) (even = Neumann, odd = Dirichlet), horn_dissolve step (2).  `sage -python`.
u(z) = sum_{n>=1} a_n sqrt(y) K_{ir}(2 pi n y) {cos, sin}(2 pi n x).  Points x_m + iY (Y < sqrt(3)/2) pulled back to the fundamental domain;
the linear system M(r) a = 0 is singular exactly at eigenvalues.  K_{ir} by the ODE (backward from an integral start), H = K e^x.
Usage: sage -python hejhal.py <out.json> <rmin> <rmax> [Y] [M0] [step]"""
import sys, math, json, time
import numpy as np
from scipy.integrate import solve_ivp

PI = math.pi


def K_start(r, X0):
    """H = K_{ir}(X0) e^{X0} and H' (derivative of K e^x) at X0 by trapezoid on int_0^T e^{-X0 (cosh t - 1)} cos(rt) dt."""
    T = math.acosh(1 + 45.0 / X0)
    n = 40000
    t = np.linspace(0, T, n + 1)
    w = np.ones(n + 1); w[0] = w[-1] = 0.5
    h = T / n
    E = np.exp(-X0 * (np.cosh(t) - 1.0))
    H = h * np.sum(w * E * np.cos(r * t))
    # K'(x) = -int e^{-x cosh t} cosh t cos(rt) dt ;  (K e^x)' = e^x (K' + K)
    Kp = -h * np.sum(w * E * np.cosh(t) * np.cos(r * t))
    Hp = Kp + H
    return H, Hp


def Kvals(r, xs):
    """K_{ir}(x) e^{x} at sorted unique xs (ascending), via backward ODE for H."""
    X0 = max(float(xs.max()) + 5.0, 1.3 * r * r / 2 + 40.0, 60.0)
    H0, Hp0 = K_start(r, X0)
    r2 = r * r

    def rhs(x, y):
        return [y[1], ((2 * x * x - x) * y[1] - (r2 - x) * y[0]) / (x * x)]

    te = np.concatenate([[X0], xs[::-1]]) if xs.max() < X0 else xs[::-1]
    te = np.unique(te)[::-1]
    sol = solve_ivp(rhs, (X0, float(xs.min())), [H0, Hp0], method="DOP853", t_eval=te, rtol=1e-13, atol=1e-300)
    xsol = sol.t[::-1]
    Hs = sol.y[0][::-1]
    return xsol, Hs


def pullback(z):
    z = complex(z)
    for _ in range(200):
        z = complex(z.real - round(z.real), z.imag)
        if abs(z) < 1 - 1e-15:
            z = -1.0 / z
        else:
            break
    return z


class Hejhal:
    def __init__(self, Y=0.4, M0=27, extra=15):
        self.Y = Y
        self.M0 = M0
        self.Q = M0 + extra
        Q = self.Q
        self.xm = (np.arange(1, Q + 1) - 0.5) / (2 * Q)
        zs = [pullback(complex(x, Y)) for x in self.xm]
        self.xs = np.array([z.real for z in zs])
        self.ys = np.array([z.imag for z in zs])
        self.n = np.arange(1, M0 + 1)

    def matrix(self, r, parity):
        M0, Q = self.M0, self.Q
        n = self.n
        args = np.concatenate([(2 * PI * np.outer(self.ys, n)).ravel(), 2 * PI * n * self.Y])
        ux = np.unique(args)
        xsol, Hs = Kvals(r, ux)
        # V_n(y) = sqrt(y) K_{ir}(2 pi n y);  we carry K e^{x}: K = H e^{-x}; scale-free: use log to avoid underflow: K e^{pi r/2}
        # use K_scaled(x) = H(x) * exp(-x + pi r / 2)
        Kf = lambda a: np.interp(a, xsol, Hs)  # linear interp is NOT used: exact grid points only
        idx = np.searchsorted(xsol, args)
        Hv = Hs[idx]
        Kv = Hv * np.exp(-args + PI * r / 2)
        Kmat = Kv[:self.ys.size * M0].reshape(Q, M0)
        VY = np.sqrt(self.Y) * Kv[self.ys.size * M0:]
        V = np.sqrt(self.ys)[:, None] * Kmat  # (Q, M0): V_n(y_m*)
        if parity == "even":
            C1 = np.cos(2 * PI * np.outer(self.xs, n))  # (Q, M0) at pulled-back x
            C2 = np.cos(2 * PI * np.outer(self.xm, n))
        else:
            C1 = np.sin(2 * PI * np.outer(self.xs, n))
            C2 = np.sin(2 * PI * np.outer(self.xm, n))
        # M[l,n] = delta V_l(Y) - (2/Q) sum_m V_n(y_m*) C1[m,n] C2[m,l]
        B = (2.0 / Q) * (C2.T @ (V * C1))  # (l, n)
        Mat = np.diag(VY) - B
        return Mat

    def sigma(self, r, parity):
        Mat = self.matrix(r, parity)
        # column scaling
        cs = np.linalg.norm(Mat, axis=0)
        Mat = Mat / cs[None, :]
        return np.linalg.svd(Mat, compute_uv=False)[-1]


def scan(H, parity, rmin, rmax, step):
    grid = np.arange(rmin, rmax + step / 2, step)
    sg = np.array([H.sigma(r, parity) for r in grid])
    cand = [i for i in range(1, len(grid) - 1) if sg[i] <= sg[i - 1] and sg[i] <= sg[i + 1]]
    out = []
    for i in cand:
        c, w = grid[i], step
        best = sg[i]
        for it in range(11):
            xs = c + w * np.linspace(-1, 1, 21)
            vals = np.array([H.sigma(x, parity) for x in xs])
            j = int(np.argmin(vals))
            c, best = xs[j], vals[j]
            w /= 5
        out.append((float(c), float(best), float(sg[i])))
    return out


if __name__ == "__main__":
    outp = sys.argv[1]
    rmin, rmax = float(sys.argv[2]), float(sys.argv[3])
    Y = float(sys.argv[4]) if len(sys.argv) > 4 else 0.4
    M0 = int(sys.argv[5]) if len(sys.argv) > 5 else 27
    step = float(sys.argv[6]) if len(sys.argv) > 6 else 0.005
    t0 = time.time()
    H = Hejhal(Y, M0)
    res = {}
    for par in ("even", "odd"):
        res[par] = scan(H, par, rmin, rmax, step)
        print(par, [(round(a, 8), '%.0e' % b) for a, b, c in res[par]], flush=True)
    json.dump(dict(Y=Y, M0=M0, step=step, rmin=rmin, rmax=rmax, res=res, secs=time.time() - t0), open(outp, "w"))
    print("secs", time.time() - t0)
