#!/usr/bin/python3
"""
magic_core.py  (stdlib only; run with /usr/bin/python3 -I)

Viazovska's E8 magic function, built from the SAME contour integrals as the Lean copy
  new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/Dim8/MagicFunction/{a,b}/Basic.lean
and normalised as in .../Dim8/MagicFunction/g/Basic.lean :
      g = (pi*I/8640) * a  -  (I/(240*pi)) * b ,   a, b radial in u = |x|^2 ,
      F a = a, F b = -b (8-dim Fourier transform), g(0) = 1, F g(0) = 1.

Also: complex lgamma/digamma, zeta (Euler-Maclaurin), zero finder (copied from lp_margin/lpmargin_numerics.py),
Gauss-Legendre rule, Jacobi eigenvalue solver, Cholesky.
"""
import cmath, math, sys, os, json
from fractions import Fraction

PI = math.pi
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- Gauss-Legendre
_GL = {}
def gauss_legendre(n):
    if n in _GL:
        return _GL[n]
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(PI * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        p0, p1 = 1.0, x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        xs.append(x); ws.append(2 / ((1 - x * x) * dp * dp))
    _GL[n] = (xs, ws)
    return xs, ws

def panel_nodes(edges, npts):
    """composite Gauss-Legendre: list of (t, w)"""
    xs, ws = gauss_legendre(npts)
    out = []
    for a, b in zip(edges[:-1], edges[1:]):
        m, h = 0.5 * (a + b), 0.5 * (b - a)
        for x, w in zip(xs, ws):
            out.append((m + h * x, h * w))
    return out

# ---------------------------------------------------------------- number theory tables
def sigma(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)

NQ = 40
SIG1 = [0] + [sigma(n, 1) for n in range(1, NQ + 1)]
SIG3 = [0] + [sigma(n, 3) for n in range(1, NQ + 1)]
SIG5 = [0] + [sigma(n, 5) for n in range(1, NQ + 1)]

def _nterms(absq):
    # number of q-series terms so that absq^n < 1e-22
    if absq <= 0:
        return 2
    return min(NQ, 2 + int(51.0 / max(-math.log(absq), 1e-9)))

def phi0(z):
    """phi_0 = (E2 E4 - E6)^2 / Delta ,  (E2E4-E6) = 720 sum n sigma3(n) q^n  (Ramanujan), q = e^{2 pi i z}."""
    q = cmath.exp(2j * PI * z)
    N = _nterms(abs(q))
    s = 0j
    qp = 1 + 0j
    for n in range(1, N + 1):
        s += n * SIG3[n] * qp          # s = sum n sigma3(n) q^{n-1}
        qp *= q
    P = 1 + 0j
    qn = q
    for n in range(1, N + 1):
        P *= (1 - qn) ** 24
        qn *= q
    return 720.0 ** 2 * q * s * s / P

def eis(z):
    q = cmath.exp(2j * PI * z)
    N = _nterms(abs(q))
    e2 = e4 = e6 = 1 + 0j
    qn = q
    for n in range(1, N + 1):
        e2 -= 24 * SIG1[n] * qn
        e4 += 240 * SIG3[n] * qn
        e6 -= 504 * SIG5[n] * qn
        qn *= q
    P = 1 + 0j
    qn = q
    for n in range(1, N + 1):
        P *= (1 - qn) ** 24
        qn *= q
    return e2, e4, e6, q * P

# ---------------------------------------------------------------- theta fourth powers  A=th2^4, B=th3^4, C=th4^4
def _ABC_direct(z):
    p = cmath.exp(1j * PI * z)
    ap = abs(p)
    nmax = 3
    while ap ** (nmax * nmax) > 1e-24 and nmax < 400:
        nmax += 1
    th3 = 1 + 0j; th4 = 1 + 0j
    for n in range(1, nmax + 1):
        t = cmath.exp(1j * PI * z * n * n)
        th3 += 2 * t
        th4 += 2 * t * (-1) ** n
    th2 = 0j
    for n in range(0, nmax + 1):
        th2 += 2 * cmath.exp(1j * PI * z * (n + 0.5) ** 2)
    return th2 ** 4, th3 ** 4, th4 ** 4

def ABC(z):
    """(H2,H3,H4) = (theta2^4, theta3^4, theta4^4)(z) for any z in the upper half plane.
    T: A(z+1)=-A, B(z+1)=C, C(z+1)=B ; S: A(-1/z)=-z^2 C(z), B(-1/z)=-z^2 B(z), C(-1/z)=-z^2 A(z)."""
    if z.imag >= 0.5:
        return _ABC_direct(z)
    n = round(z.real)
    if n != 0:
        A, B, C = ABC(z - n)
        if n % 2 == 0:
            return A, B, C
        return -A, C, B
    zp = -1 / z                      # S-image, Im zp = y/|z|^2 > y
    Ap, Bp, Cp = ABC(zp)
    f = -zp * zp
    # A(z) = A(-1/zp) = -zp^2 C(zp) ...
    return f * Cp, f * Bp, f * Ap

def psiI(z):
    A, B, C = ABC(z)
    return 128 * (B + C) / A ** 2 + 128 * (C - A) / B ** 2

def psiT(z):                      # psi_T = psi_I | T :  psi_T(z) = psi_I(z+1)
    return psiI(z + 1)

def psiS(z):                      # psi_S(z) = psi_I(-1/z) z^2, closed form: -128(A+B)/C^2 + 128(C-A)/B^2
    A, B, C = ABC(z)
    return -128 * (A + B) / C ** 2 + 128 * (C - A) / B ** 2

# ---------------------------------------------------------------- quadrature layouts (fixed; u-dependence is only the exponentials)
def _edges_geom(lo, hi, ratio):
    e = [0.0, lo]
    while e[-1] * ratio < hi:
        e.append(e[-1] * ratio)
    e.append(hi)
    return e

class MagicTables:
    """Precomputed integrand values on fixed Gauss-Legendre layouts.
       a'(u) = I1+...+I6 (Lean a'), b'(u) = J1+...+J6 (Lean b'), u = |x|^2."""
    def __init__(self):
        # vertical segments t in (0,1]
        self.vert = panel_nodes(_edges_geom(0.01, 1.0, 1.35), 14)
        # horizontal segments t in [0,1]
        self.horz = panel_nodes([k / 24.0 for k in range(25)], 14)
        # rays t in [1, T]
        ea = [1 + 0.05 * k for k in range(0, 31)] + [2.5 + 0.5 * k for k in range(1, 14)]
        self.rayA = panel_nodes(ea, 12)                        # to t = 9   (phi0)
        eb = [1 + 0.05 * k for k in range(0, 31)] + [2.5 + 0.5 * k for k in range(1, 28)]
        self.rayB = panel_nodes(eb, 12)                        # to t = 16  (psiS)
        # phi0-side values
        self.p_v = [phi0(1j / t) * t * t for t, w in self.vert]          # t^2 phi0(i/t)
        self.p_h2 = [phi0(-1 / (t + 1j)) * (t + 1j) ** 2 for t, w in self.horz]     # phi0(-1/(z+1))(z+1)^2, z=-1+t+i
        self.p_h4 = [phi0(-1 / (-t + 1j)) * (-t + 1j) ** 2 for t, w in self.horz]   # phi0(-1/(z-1))(z-1)^2, z=1-t+i
        self.p_r = [phi0(1j * t) for t, w in self.rayA]
        # psi-side values
        self.s_v = [psiI(1j * t) for t, w in self.vert]                  # psi_I(it)  (= psi_T(-1+it) = psi_T(1+it))
        self.s_h2 = [psiI(t + 1j) for t, w in self.horz]                 # psi_T(-1+t+i) = psi_I(t+i)
        self.s_h4 = [psiI(-t + 1j) for t, w in self.horz]                # psi_T(1-t+i) = psi_I(2-t+i) = psi_I(-t+i)
        self.s_r = [psiS(1j * t) for t, w in self.rayB]

    def a_prime(self, u):
        """a'(u) (complex; purely imaginary on the real axis)"""
        e1 = cmath.exp(-1j * PI * u); e3 = 1 / e1
        I1 = I3 = I5 = 0j
        for (t, w), p in zip(self.vert, self.p_v):
            ex = math.exp(-PI * u * t) * p * w
            I1 += ex
            I5 += ex
        I1 *= -1j * e1                      # Phi1 = -i t^2 phi0(i/t) e^{-i pi u} e^{-pi u t}
        I3 = I1 * 0 + 0j
        S = sum(math.exp(-PI * u * t) * p * w for (t, w), p in zip(self.vert, self.p_v))
        I1 = -1j * e1 * S
        I3 = -1j * e3 * S
        I5 = 2j * S                          # I5' = -2 * int Phi5 = 2i int t^2 phi0(i/t) e^{-pi u t}
        I2 = I4 = 0j
        for (t, w), p2, p4 in zip(self.horz, self.p_h2, self.p_h4):
            I2 += w * p2 * cmath.exp(1j * PI * u * (-1 + t + 1j))
            I4 += -1 * w * p4 * cmath.exp(1j * PI * u * (1 - t + 1j))
        I6 = 0j
        for (t, w), p in zip(self.rayA, self.p_r):
            I6 += w * p * math.exp(-PI * u * t)
        I6 *= 2j
        return I1 + I2 + I3 + I4 + I5 + I6

    def b_prime(self, u):
        e1 = cmath.exp(-1j * PI * u); e3 = 1 / e1
        S = sum(math.exp(-PI * u * t) * p * w for (t, w), p in zip(self.vert, self.s_v))
        J1 = 1j * e1 * S                   # int i psi_I(it) e^{pi i u(-1+it)}
        J3 = 1j * e3 * S
        J5 = -2j * S
        J2 = J4 = 0j
        for (t, w), p2, p4 in zip(self.horz, self.s_h2, self.s_h4):
            J2 += w * p2 * cmath.exp(1j * PI * u * (-1 + t + 1j))
            J4 += -1 * w * p4 * cmath.exp(1j * PI * u * (1 - t + 1j))
        J6 = 0j
        for (t, w), p in zip(self.rayB, self.s_r):
            J6 += w * p * math.exp(-PI * u * t)
        J6 *= -2j
        return J1 + J2 + J3 + J4 + J5 + J6

    def parts(self, u):
        """(g_a, g_b, f, fhat) at u = |x|^2 : g_a = (pi i/8640) a (F=+1), g_b = -(i/(240 pi)) b (F=-1)."""
        a = self.a_prime(u); b = self.b_prime(u)
        ga = (PI * 1j / 8640.0) * a
        gb = -(1j / (240.0 * PI)) * b
        return ga, gb

# ---------------------------------------------------------------- complex gamma / digamma / zeta / zeros  (copied from lp_margin)
def bernoulli(nmax):
    B = [Fraction(0)] * (nmax + 1)
    B[0] = Fraction(1)
    for m in range(1, nmax + 1):
        B[m] = -sum(math.comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)
    return B
_BN = bernoulli(40)
B2k = [float(_BN[2 * k]) for k in range(0, 20)]

def lgamma_c(z, shift=14):
    acc = 0j; w = z
    for _ in range(shift):
        acc -= cmath.log(w); w += 1
    s = (w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2 * PI)
    for k in range(1, 9):
        s += B2k[k] / (2 * k * (2 * k - 1) * w ** (2 * k - 1))
    return s + acc

def digamma_c(z, shift=14):
    acc = 0j; w = z
    for _ in range(shift):
        acc -= 1 / w; w += 1
    s = cmath.log(w) - 1 / (2 * w)
    for k in range(1, 9):
        s -= B2k[k] / (2 * k * w ** (2 * k))
    return s + acc

def zeta_em(s, M=12):
    t = abs(s.imag)
    N = int(t / 3) + 15
    logs = [math.log(n) for n in range(1, N + 1)]
    z = sum(cmath.exp(-s * logs[n - 1]) for n in range(1, N))
    lN = logs[N - 1]
    NmS = cmath.exp(-s * lN)
    z += NmS * N / (s - 1) + NmS / 2
    tail = 0j; poch = s
    for k in range(1, M + 1):
        if k > 1:
            poch = poch * (s + 2 * k - 3) * (s + 2 * k - 2)
        ck = B2k[k] / math.factorial(2 * k) * poch
        tail += ck * NmS * N ** (-(2 * k - 1))
    return z + tail

def theta_rs(t):
    return lgamma_c(0.25 + 0.5j * t).imag - 0.5 * t * math.log(PI)

def Zfun(t):
    return (cmath.exp(1j * theta_rs(t)) * zeta_em(0.5 + 1j * t)).real

def find_zeros(tmax, step=0.1):
    zs = []
    t = 10.0; zp = Zfun(t)
    while t < tmax:
        t2 = t + step; z2 = Zfun(t2)
        if zp * z2 < 0:
            a, b, fa = t, t2, zp
            for _ in range(45):
                m = 0.5 * (a + b); fm = Zfun(m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            zs.append(0.5 * (a + b))
        t, zp = t2, z2
    return zs

def load_zeros(tmax=700.0):
    fn = os.path.join(HERE, "zeros.json")
    if os.path.exists(fn):
        d = json.load(open(fn))
        if d["tmax"] >= tmax:
            return [g for g in d["zeros"] if g < tmax]
    zs = find_zeros(tmax)
    json.dump({"tmax": tmax, "zeros": zs}, open(fn, "w"))
    return zs

def vonmangoldt_table(nmax):
    L = [0.0] * (nmax + 1)
    sieve = [True] * (nmax + 1)
    for p in range(2, nmax + 1):
        if sieve[p]:
            for m in range(p * p, nmax + 1, p):
                sieve[m] = False
            pk = p; lp = math.log(p)
            while pk <= nmax:
                L[pk] = lp; pk *= p
    return L

# ---------------------------------------------------------------- linear algebra (symmetric)
def jacobi_eigh(Ain, tol=1e-15, maxsweep=100):
    """eigenvalues (sorted ascending) and eigenvectors (columns, list of lists V[i][k]) of symmetric matrix."""
    n = len(Ain)
    A = [row[:] for row in Ain]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for sweep in range(maxsweep):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        d = sum(A[i][i] ** 2 for i in range(n))
        if off <= (tol ** 2) * max(d, 1e-300):
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p] = c * vkp - s * vkq; V[k][q] = s * vkp + c * vkq
    ev = [A[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: ev[i])
    return [ev[i] for i in order], [[V[r][i] for i in order] for r in range(n)]

def cholesky(A):
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                if s <= 0:
                    raise ValueError("not positive definite (pivot %g at %d)" % (s, i))
                L[i][j] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return L

def gen_eigh(G, N):
    """smallest/all generalized eigenvalues of G v = lam N v (G,N symmetric, N pos def). returns (ev, vecs-in-original-coords)."""
    n = len(G)
    L = cholesky(N)
    # M = L^{-1} G L^{-T}
    def solve_lower(L, b):
        x = [0.0] * n
        for i in range(n):
            x[i] = (b[i] - sum(L[i][k] * x[k] for k in range(i))) / L[i][i]
        return x
    def solve_upper_T(L, b):          # solve L^T x = b
        x = [0.0] * n
        for i in reversed(range(n)):
            x[i] = (b[i] - sum(L[k][i] * x[k] for k in range(i + 1, n))) / L[i][i]
        return x
    # columns of G -> L^{-1} G
    Y = [solve_lower(L, [G[i][j] for i in range(n)]) for j in range(n)]       # Y[j] = L^{-1} G[:,j]
    # M = (L^{-1} (L^{-1} G)^T)^T ; since G symmetric: M = L^{-1} G L^{-T} = L^{-1} (L^{-1} G)^T
    M = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row = solve_lower(L, [Y[j][i] for j in range(n)])          # (L^{-1} Y^T)[:,i] hmm
        for j in range(n):
            M[j][i] = row[j]
    M = [[0.5 * (M[i][j] + M[j][i]) for j in range(n)] for i in range(n)]
    ev, W = jacobi_eigh(M)
    vecs = []
    for k in range(n):
        w = [W[r][k] for r in range(n)]
        vecs.append(solve_upper_T(L, w))
    return ev, vecs

class Tee:
    def __init__(self, path):
        self.f = open(path, "w")
    def p(self, *a):
        line = " ".join(str(x) for x in a)
        print(line); self.f.write(line + "\n"); self.f.flush(); sys.stdout.flush()
