# total_positivity (2026-10-24): shared code. Pure mpmath/numpy; run under `sage -python`.
#
# Every kernel here is a finite sum of "Gumbel terms" in the log variable u:
#     phi(u) = sum_n A_n exp(alpha u - c_n e^{beta u})          (u >= 0, the "right" families)
#     phi(u) = psi(-u), psi of the same form                     (u <  0, the "left" families: Fricke / evenness)
# Derivatives are exact: d^m/du^m [e^{alpha u} e^{-y}] = e^{alpha u} Q_m(y) e^{-y}, y = c e^{beta u}, with
#     Q_0 = 1,  Q_{m+1}(y) = beta y Q_m'(y) + (alpha - beta y) Q_m(y).
# Kernels:
#   polya    : Polya's Phi(u) = sum_n (4 pi^2 n^4 e^{9u/2} - 6 pi n^2 e^{5u/2}) e^{-pi n^2 e^{2u}};  int Phi e^{izu} du = Xi(z)
#   eta108   : theta_eta(e^u) e^{u/2}, theta_eta(t) = sum a(n) e^{-2 pi n t/sqrt108}, a(n) of eta(6tau)eta(18tau)
#              (weight 1, level 108); int phi e^{izu} du = Lambda_eta(1/2+iz), Lambda = (sqrt108/2pi)^s Gamma(s) L(eta,s)
#   triv<p>, eta<p> : theta_S(e^u) e^u (forward_zeros convention, centre s = 1); left side theta_D (Fricke, KAPPA=+1)
#   controls : gauss e^{-u^2} (PF_inf), gumbel e^{u-e^u} (PF_inf: transform Gamma(1+iz)), box 1_{|u|<=1} (PF_2 only)
import math, os, json, time, random
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = os.path.join(HERE, "..", "brandt_rows")
FIXCELL = {5003: 0, 20021: 2, 50021: 2}


def qpolys(alpha, beta, M):
    Q = [[mp.mpf(1)]]
    for m in range(M):
        q = Q[-1]; d = len(q)
        new = [mp.mpf(0)] * (d + 1)
        for k in range(d):
            new[k] += beta * k * q[k] + alpha * q[k]
            new[k + 1] += -beta * q[k]
        Q.append(new)
    return Q


class Family:
    """sum_n A[i] exp(alpha u - c[i] e^{beta u}); if geom, c[i] = n[i]*c1 with n = 1..len(A) (consecutive)."""
    def __init__(self, alpha, beta, A, c=None, c1=None):
        self.alpha = mp.mpf(alpha); self.beta = mp.mpf(beta)
        self.A = [mp.mpf(a) for a in A]
        self.geom = c1 is not None
        self.c1 = mp.mpf(c1) if self.geom else None
        self.c = None if self.geom else [mp.mpf(x) for x in c]
        self.Amax = max(abs(a) for a in self.A)
        self.n0 = next(i for i, a in enumerate(self.A) if a != 0)     # index of the first nonzero coefficient
        self._Q = {}

    def Q(self, M):
        if M not in self._Q: self._Q[M] = qpolys(self.alpha, self.beta, M)
        return self._Q[M]

    def derivs(self, u, M=0):
        """[f^{(0)}(u), ..., f^{(M)}(u)] at u (any real u where the sum converges)."""
        u = mp.mpf(u); E = mp.exp(self.beta * u)
        ycut = (mp.mp.dps + 25) * mp.log(10) + mp.log(self.Amax + 1) + 30 * (M + 1)
        Q = self.Q(M)
        out = [mp.mpf(0)] * (M + 1)
        if self.geom:
            w = mp.exp(-self.c1 * E); e = mp.mpf(1)
            nmax = self.n0 + int(ycut / (self.c1 * E)) + 2       # terms down to e^{-ycut} relative to the first nonzero one
            if nmax > len(self.A):
                if self.c1 * E * len(self.A) < ycut * 0.999: raise RuntimeError("truncation: need n up to %d > %d" % (nmax, len(self.A)))
                nmax = len(self.A)
            for i in range(nmax):
                e *= w
                a = self.A[i]
                if a == 0: continue
                y = (i + 1) * self.c1 * E
                yp = [mp.mpf(1)]
                for k in range(M): yp.append(yp[-1] * y)
                ae = a * e
                for m in range(M + 1):
                    q = Q[m]
                    out[m] += ae * mp.fsum(q[k] * yp[k] for k in range(len(q)))
        else:
            y0 = self.c[self.n0] * E
            for a, c in zip(self.A, self.c):
                y = c * E
                if y > ycut + y0: continue
                yp = [mp.mpf(1)]
                for k in range(M): yp.append(yp[-1] * y)
                ae = a * mp.exp(-y)
                for m in range(M + 1):
                    q = Q[m]
                    out[m] += ae * mp.fsum(q[k] * yp[k] for k in range(len(q)))
        ea = mp.exp(self.alpha * u)
        return [ea * o for o in out]


class Kernel:
    def __init__(self, name, right, left, even, note=""):
        self.name = name; self.right = right; self.left = left; self.even = even; self.note = note

    def derivs(self, u, M=0):
        u = mp.mpf(u)
        if u >= 0:
            fams, w, sg = self.right, u, 1
        else:
            fams, w, sg = self.left, -u, -1
        tot = [mp.mpf(0)] * (M + 1)
        for f in fams:
            d = f.derivs(w, M)
            for m in range(M + 1): tot[m] += d[m]
        return [tot[m] * (sg ** m) for m in range(M + 1)]

    def __call__(self, u):
        return self.derivs(u, 0)[0]

    def direct(self, u):
        """Right families evaluated at negative u directly (no Fricke): for the evenness / Fricke check."""
        return mp.fsum(f.derivs(u, 0)[0] for f in self.right)


class FuncKernel:
    """Controls given by a closed form f(u) and its derivatives via mp.diff (smooth) or exact (box)."""
    def __init__(self, name, f, even, note="", smooth=True):
        self.name = name; self.f = f; self.even = even; self.note = note; self.smooth = smooth
    def __call__(self, u): return self.f(mp.mpf(u))
    def derivs(self, u, M=0):
        if not self.smooth: return [self.f(mp.mpf(u))] + [mp.mpf(0)] * M
        return [mp.diff(self.f, mp.mpf(u), m) for m in range(M + 1)]


# ---------------------------------------------------------------- kernels
def eta_coeffs(nmax):
    """a(n), n = 0..nmax, of eta(6 tau) eta(18 tau) = q prod (1-q^{6k})(1-q^{18k}), exact integers."""
    c = [0] * (nmax + 1)
    if nmax >= 1: c[1] = 1
    poly = np.zeros(nmax + 1, dtype=object); poly[0] = 1
    for step in (6, 18):
        k = 1
        while step * k <= nmax:
            d = step * k
            poly[d:] = poly[d:] - poly[:nmax + 1 - d]
            k += 1
    out = [0] * (nmax + 1)
    for n in range(1, nmax + 1): out[n] = int(poly[n - 1])
    return out


def make_kernel(name):
    pi = mp.pi
    if name == "polya":
        NN = 60
        f1 = Family(mp.mpf(9) / 2, 2, [4 * pi ** 2 * n ** 4 for n in range(1, NN)], c=[pi * n * n for n in range(1, NN)])
        f2 = Family(mp.mpf(5) / 2, 2, [-6 * pi * n ** 2 for n in range(1, NN)], c=[pi * n * n for n in range(1, NN)])
        return Kernel(name, [f1, f2], [f1, f2], True, "Polya Phi; Phi(-u) = Phi(u) (Jacobi)")
    if name == "eta108":
        a = eta_coeffs(4000)
        f = Family(mp.mpf(1) / 2, 1, a[1:], c1=2 * pi / mp.sqrt(108))
        return Kernel(name, [f], [f], True, "theta_eta(e^u) e^{u/2}; theta(1/t) = t theta(t) (Fricke W_108, eps = +1)")
    if name.startswith("triv") or name.startswith("eta"):
        row = "triv" if name.startswith("triv") else "eta"
        p = int(name[len(row):])
        Z = np.load(os.path.join(ROWS, "rows_%d.npz" % p))
        if row == "eta":
            S = [int(round(x)) for x in Z["G"][1][1].real]
            D = [int(round(x)) for x in Z["D_f%d_r1" % FIXCELL[p]].real]
            assert np.max(np.abs(Z["G"][1][1].real - np.round(Z["G"][1][1].real))) == 0
            Sm = [mp.mpf(x) for x in S]; Dm = [mp.mpf(x) for x in D]
        else:
            G0 = [int(round(x)) for x in Z["G"][0][0].real]; sg = [int(round(x)) for x in Z["sig"]]
            Sm = [mp.mpf(G0[n]) - mp.mpf(216 * sg[n]) / (p - 1) for n in range(len(G0))]
            Dm = Sm
        Sm[0] = mp.mpf(0); Dm[0] = mp.mpf(0)
        c1 = 2 * pi / mp.sqrt(p)
        fr = Family(1, 1, Sm[1:], c1=c1); fl = Family(1, 1, Dm[1:], c1=c1)
        return Kernel(name, [fr], [fl], row == "triv", "theta_S(e^u) e^u at p = %d (%s row); u < 0 by Fricke theta_S(1/y) = y^2 theta_D(y)" % (p, row))
    if name == "gauss":
        return FuncKernel(name, lambda u: mp.exp(-u * u), True, "e^{-u^2}: PF_inf (Schoenberg), transform Gaussian (no zeros)")
    if name == "gumbel":
        return FuncKernel(name, lambda u: mp.exp(u - mp.exp(u)), False, "e^{u - e^u}: PF_inf, transform Gamma(1+iz) (no zeros)")
    if name == "box":
        return FuncKernel(name, lambda u: mp.mpf(1) if abs(u) <= 1 + mp.mpf(10) ** -30 else mp.mpf(0), True,
                          "1_{|u|<=1}: PF_2 only (transform 2 sin z/z has real zeros)", smooth=False)
    raise ValueError(name)


# ---------------------------------------------------------------- linear algebra helpers
def det_pp(M):
    """Determinant by Gaussian elimination with partial pivoting and NO singularity tolerance (mpmath's det returns 0
    when a pivot is below eps*||M||, which zeroes genuine minors whose rows differ in scale by > 10^dps)."""
    n = M.rows; A = M.copy(); det = mp.mpf(1)
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r, c]))
        if A[p, c] == 0: return mp.mpf(0)
        if p != c:
            for j in range(n): A[p, j], A[c, j] = A[c, j], A[p, j]
            det = -det
        piv = A[c, c]; det *= piv
        for r in range(c + 1, n):
            f = A[r, c] / piv
            if f == 0: continue
            for j in range(c + 1, n): A[r, j] -= f * A[c, j]
    return det


def norm_minor(M):
    """det(M) / prod of Euclidean row norms (Hadamard ratio, in [-1, 1]); rows are normalised before elimination."""
    k = M.rows
    rn = mp.mpf(1); B = M.copy()
    for i in range(k):
        r = mp.sqrt(mp.fsum(M[i, j] ** 2 for j in range(k)))
        if r == 0: return mp.mpf(0), mp.mpf(0)
        rn *= r
        for j in range(k): B[i, j] = M[i, j] / r
    nd = det_pp(B)
    return nd * rn, nd


def leading_minors_signs(M):
    """Signs/normalised values of the leading principal minors det M[:N,:N], N = 1..n, by Gaussian elimination
    without pivoting (pivot_N = det_N / det_{N-1}); stops at the first nonpositive pivot."""
    n = M.rows; A = M.copy()
    dets = []; det = mp.mpf(1)
    floor = mp.mpf(10) ** (-int(0.6 * mp.mp.dps))
    for N in range(n):
        piv = A[N, N]
        if abs(piv) < floor * abs(M[N, N]):        # pivot below working precision: stop, report the floor
            return dets, ("floor", N + 1)
        det *= piv
        dets.append(det)
        if piv <= 0: return dets, N + 1
        for i in range(N + 1, n):
            f = A[i, N] / piv
            if f == 0: continue
            for j in range(N, n): A[i, j] -= f * A[N, j]
    return dets, None
