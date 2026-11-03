#!/usr/bin/python3
"""
weil_lib.py : test functions on the log line (even, real) and the Weil form, in the normalisation of
Definitions/Def_RH_Thesis_WeilForm.lean :   g even real on R_w ;  ghat(tau) = int g(w) cos(tau w) dw ;
  M0(g) = int g(w) e^{-w/2} dw = ghat(i/2)  (pole moment, the 'photon' functional) ;
  W(g) = 2 M0^2 + (1/pi) int_0^inf ghat^2 k dtau - 2 sum_n Lambda(n) n^{-1/2} A_g(log n)      (x = infinity)
       = sum_rho ghat(gamma_rho)^2   (rho over ALL non-trivial zeros, both signs of gamma; explicit formula, checked below)
  A(g) = W(g) - 2 M0(g)^2     (the 'Lorentzian' form: B = -A has one positive direction, the photon, if the Weil
                               form is positive on {M0 = 0})
FOLD F1 (the one asked for):   radial f on R^8 (f(x) = F(|x|^2) = f(r)),  g_f(t) := e^{4t} f(e^t),  t = ln r,
  so  ghat_f(tau) = Re M_f(4 + i tau),  M_f(s) = int_0^inf f(r) r^{s-1} dr,   and the window is the even part of g_f.
Dilation  f(x) -> f(lambda x),  lambda = e^c  is the translation  g(t) -> e^{-4c} g(t+c).
"""
import sys, math, cmath, json, operator
sys.path.insert(0, ".")
from magic_core import *

mul = operator.mul
D = json.load(open("profiles.json"))
H = D["h"]; K0 = D["KMIN"]; K1 = D["KMAX"]
ZEROS = load_zeros(700.0)
NZ = len(ZEROS)
J = 3600                                  # symmetric grid j in [-J, J], t_j = j H, |t| <= 9
TG = [j * H for j in range(-J, J + 1)]
COSH_HALF = [math.cosh(0.5 * t) for t in TG]

def _prof(Fu):
    """g(t_k) = e^{4 t_k} F(e^{2 t_k}) on the stored grid k = K0..K1"""
    return [math.exp(4 * (K0 + i) * H) * Fu[i] for i in range(K1 - K0 + 1)]

def _uvals():
    return [math.exp(2 * (K0 + i) * H) for i in range(K1 - K0 + 1)]

def laguerre_alpha3(n, x):
    l0, l1 = 1.0, 4.0 - x
    if n == 0:
        return l0
    for k in range(1, n):
        l0, l1 = l1, ((2 * k + 4 - x) * l1 - (k + 3) * l0) / (k + 1)
    return l1

def seeds():
    """name -> (profile list g_k, parity eps or None)"""
    S = {}
    ga, gb = D["ga"], D["gb"]
    S["ga"] = (_prof(ga), +1)
    S["gb"] = (_prof(gb), -1)
    S["f8"] = (_prof([x + y for x, y in zip(ga, gb)]), None)
    S["f8hat"] = (_prof([x - y for x, y in zip(ga, gb)]), None)
    us = _uvals()
    for n in range(0, 6):
        S["lag%d" % n] = (_prof([laguerre_alpha3(n, 2 * PI * u) * math.exp(-PI * u) for u in us]), (-1) ** n)
    S["ctl_sin2"] = (_prof([math.sin(PI * u / 2) ** 2 * math.exp(-PI * u / 2) for u in us]), None)
    return S

def _get(G, k):
    i = k - K0
    return G[i] if 0 <= i < len(G) else 0.0

def sarr(G, m):
    """even array  s(t_j) = (G(t_j+c)+G(-t_j+c))/2 , c = m H"""
    return [0.5 * (_get(G, j + m) + _get(G, -j + m)) for j in range(-J, J + 1)]

class Seed:
    def __init__(self, name, G, eps):
        self.name, self.G, self.eps = name, G, eps
        self.Mz = [sum(H * G[i] * cmath.exp(1j * z * (K0 + i) * H) for i in range(len(G))) for z in ZEROS]
        self.Mp = sum(H * G[i] * math.exp(0.5 * (K0 + i) * H) for i in range(len(G)))     # M_f(4.5)
        self.Mm = sum(H * G[i] * math.exp(-0.5 * (K0 + i) * H) for i in range(len(G)))    # M_f(3.5)
        self.M4 = sum(H * G[i] for i in range(len(G)))                                    # M_f(4)
    def Mfun(self, tau):
        return sum(H * self.G[i] * cmath.exp(1j * tau * (K0 + i) * H) for i in range(len(self.G)))

class Fn:
    """one even real test function: sampled array, ghat at the zero ordinates, M0, and (optional) a callable ghat"""
    def __init__(self, name, arr, vec, m0, ghat=None, meta=None):
        self.name, self.arr, self.vec, self.m0, self.ghat, self.meta = name, arr, vec, m0, ghat, meta or {}
    def W(self, other=None):
        o = other or self
        return 2.0 * sum(map(mul, self.vec, o.vec))
    def N(self, other=None):
        o = other or self
        return H * sum(map(mul, self.arr, o.arr))
    def A(self, other=None):
        o = other or self
        return self.W(o) - 2.0 * self.m0 * o.m0

def dilate(seed, m, name=None):
    c = m * H
    vec = [(cmath.exp(-1j * z * c) * Mz).real for z, Mz in zip(ZEROS, seed.Mz)]
    m0 = 0.5 * (math.exp(-0.5 * c) * seed.Mp + math.exp(0.5 * c) * seed.Mm)
    arr = sarr(seed.G, m)
    def ghat(tau, seed=seed, c=c):
        return (cmath.exp(-1j * tau * c) * seed.Mfun(tau)).real
    return Fn(name or "%s@%+.3f" % (seed.name, c), arr, vec, m0, ghat, {"seed": seed.name, "c": c})

def gauss(s):
    arr = [math.exp(-t * t / (2 * s * s)) for t in TG]
    vec = [s * math.sqrt(2 * PI) * math.exp(-0.5 * s * s * z * z) for z in ZEROS]
    return Fn("gauss(s=%g)" % s, arr, vec, s * math.sqrt(2 * PI) * math.exp(s * s / 8),
              lambda tau: s * math.sqrt(2 * PI) * math.exp(-0.5 * s * s * tau * tau), {"kind": "gauss", "s": s})

def gabor(s, T):
    arr = [math.exp(-t * t / (2 * s * s)) * math.cos(T * t) for t in TG]
    a = s * math.sqrt(2 * PI) / 2
    f = lambda tau: a * (math.exp(-0.5 * s * s * (tau - T) ** 2) + math.exp(-0.5 * s * s * (tau + T) ** 2))
    vec = [f(z) for z in ZEROS]
    m0 = s * math.sqrt(2 * PI) * math.exp(-0.5 * s * s * (T * T - 0.25)) * math.cos(0.5 * s * s * T)
    return Fn("gabor(s=%g,T=%g)" % (s, T), arr, vec, m0, f, {"kind": "gabor", "s": s, "T": T})

def bump(L):
    """compactly supported smooth window exp(-1/(1-(w/L)^2)) on |w|<L ; ghat by quadrature at the zeros"""
    arr = [math.exp(-1.0 / (1.0 - (t / L) ** 2)) if abs(t) < L else 0.0 for t in TG]
    m0 = H * sum(a * c for a, c in zip(arr, COSH_HALF))
    def f(tau):
        return H * sum(a * math.cos(tau * t) for a, t in zip(arr, TG))
    vec = [f(z) for z in ZEROS]
    return Fn("bump(L=%g)" % L, arr, vec, m0, f, {"kind": "bump", "L": L})

def gram(fns, form="W"):
    n = len(fns)
    G = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for k in range(i, n):
            if form == "W":
                v = fns[i].W(fns[k])
            elif form == "N":
                v = fns[i].N(fns[k])
            else:
                v = fns[i].A(fns[k])
            G[i][k] = G[k][i] = v
    return G

def corr(G):
    n = len(G)
    d = [math.sqrt(G[i][i]) for i in range(n)]
    return [[G[i][j] / (d[i] * d[j]) for j in range(n)] for i in range(n)]

def kfun(tau):
    return digamma_c(0.25 + 0.5j * tau).real - math.log(PI)

def direct_weil(fn, taumax=300.0, dtau=0.05, nmax=600):
    """W by the explicit-formula side (poles + archimedean - primes), no zeros used."""
    ntau = int(taumax / dtau) + 1
    taus = [i * dtau for i in range(ntau)]
    gh = [fn.ghat(t) for t in taus]
    wts = [0.5 if i in (0, ntau - 1) else 1.0 for i in range(ntau)]
    g2 = [x * x for x in gh]
    arch = dtau * sum(w * x * kfun(t) for w, x, t in zip(wts, g2, taus)) / PI
    pole = 2 * fn.m0 ** 2
    L = vonmangoldt_table(nmax)
    prime = 0.0
    for n in range(2, nmax + 1):
        if L[n] == 0.0:
            continue
        ln = math.log(n)
        An = dtau * sum(w * x * math.cos(t * ln) for w, x, t in zip(wts, g2, taus)) / PI
        prime += L[n] / math.sqrt(n) * An
    return pole + arch - 2 * prime, pole, arch, 2 * prime, gh, taus

def sym_eig_report(M):
    ev, V = jacobi_eigh(M)
    return ev, V

# ------------------------------------------------------------------------------------------------
# stretched fold  (kappa = 2 : "F1u", Mellin in u = |x|^2, so that the Fourier variable of the window is the
#   ordinate gamma of the zero itself, because the E8 Epstein zeta Z(w) = 240 2^-w zeta(w) zeta(w-3) lives in the
#   u-Mellin variable w with zeros at w = 1/2 + i gamma).   window  g_kappa(w) = g(w/kappa),  ghat_kappa(tau) = kappa ghat(kappa tau)
_MZK = {}
def _interp(G, x):
    k = math.floor(x); fr = x - k
    return (1 - fr) * _get(G, k) + fr * _get(G, k + 1)

def dilate_k(seed, m, kappa, name=None):
    """window coordinate shift c_w = kappa * m * H ; member = even part of w -> g((w + c_w)/kappa)"""
    if kappa == 1:
        return dilate(seed, m, name)
    ct = m * H; cw = kappa * ct
    key = (seed.name, kappa)
    if key not in _MZK:
        _MZK[key] = (
            [seed.Mfun(kappa * z) if kappa * z < 1000 else 0j for z in ZEROS],
            sum(H * seed.G[i] * math.exp(0.5 * kappa * (K0 + i) * H) for i in range(len(seed.G))),
            sum(H * seed.G[i] * math.exp(-0.5 * kappa * (K0 + i) * H) for i in range(len(seed.G))))
    Mzk, Mpk, Mmk = _MZK[key]
    vec = [kappa * (cmath.exp(-1j * kappa * z * ct) * M).real if kappa * z < 1000 else 0.0 for z, M in zip(ZEROS, Mzk)]
    m0 = 0.5 * kappa * (math.exp(-0.5 * cw) * Mpk + math.exp(0.5 * cw) * Mmk)
    G = seed.G
    arr = [0.5 * (_interp(G, j / kappa + m) + _interp(G, -j / kappa + m)) for j in range(-J, J + 1)]
    def ghat(tau, seed=seed, kappa=kappa, ct=ct):
        return kappa * (cmath.exp(-1j * kappa * tau * ct) * seed.Mfun(kappa * tau)).real
    return Fn(name or "%s@%+.3f[k%g]" % (seed.name, cw, kappa), arr, vec, m0, ghat, {"seed": seed.name, "c": cw, "kappa": kappa})

def direct_gram(fns, taumax=300.0, dtau=0.05, nmax=6000):
    """polarised explicit-formula Gram matrix (no zeros): W(g,h) = 2 M0(g) M0(h) + (1/pi) int ghat hhat k - 2 sum Lambda(n) n^{-1/2} A_{g,h}(log n)"""
    ntau = int(taumax / dtau) + 1
    taus = [i * dtau for i in range(ntau)]
    wts = [0.5 if i in (0, ntau - 1) else 1.0 for i in range(ntau)]
    ks = [kfun(t) for t in taus]
    gh = [[fn.ghat(t) for t in taus] for fn in fns]
    L = vonmangoldt_table(nmax)
    ns = [n for n in range(2, nmax + 1) if L[n] != 0.0]
    n = len(fns)
    Gd = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            pr = [w * a * b for w, a, b in zip(wts, gh[i], gh[j])]
            arch = dtau * sum(p * k for p, k in zip(pr, ks)) / PI
            primes = 0.0
            for nn in ns:
                ln = math.log(nn)
                primes += L[nn] / math.sqrt(nn) * dtau * sum(p * math.cos(t * ln) for p, t in zip(pr, taus)) / PI
            v = 2 * fns[i].m0 * fns[j].m0 + arch - 2 * primes
            Gd[i][j] = Gd[j][i] = v
    return Gd
