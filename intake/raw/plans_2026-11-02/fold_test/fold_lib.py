#!/usr/bin/python3
"""
fold_lib.py  (stdlib only, run with /usr/bin/python3 -I)  -- shared machinery for the fold test on the lattice ladder
D = 1 (Z), 2 (Z^2), 4 (Z^4), 8 (E8), 16 (E8+E8).
Conventions (u = |x|^2, m = |v|^2 lattice norms):
  Z_D(w)   = sum_{v != 0} |v|^{-2w} = sum_m r_D(m) m^{-w}
  Lam_D(w) = pi^{-w} Gamma(w) Z_D(w),   Lam_D(D/2 - w) = Lam_D(w),  poles at w = 0, D/2 only
  D=1 : Z = 2 zeta(2w)                          (zeros w = rho/2)
  D=2 : Z = 4 zeta(w) L(w,chi4)                 (zeros: zeta zeros and L(chi4) zeros, Re w = 1/2)
  D=4 : Z = 8 (1-4^{1-w}) zeta(w) zeta(w-1)     (zeros: rho, rho+1, and w = 1 + i pi k/ln2, k != 0)
  D=8 : Z = 240 2^{-w} zeta(w) zeta(w-3)        (zeros rho, rho+3)
  D=16: Z = 480 2^{-w} zeta(w) zeta(w-7)        (zeros rho, rho+7)
Provenance: lgamma_c / digamma_c / zeta_em / vonmangoldt copied from ../magic_weil/magic_core.py (same author, same checks).
"""
import cmath, math, os, json
from fractions import Fraction
PI = math.pi
HERE = os.path.dirname(os.path.abspath(__file__))

def bernoulli(nmax):
    B = [Fraction(0)] * (nmax + 1); B[0] = Fraction(1)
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

def gamma_c(z):
    return cmath.exp(lgamma_c(z))

def digamma_c(z, shift=14):
    acc = 0j; w = z
    for _ in range(shift):
        acc -= 1 / w; w += 1
    s = cmath.log(w) - 1 / (2 * w)
    for k in range(1, 9):
        s -= B2k[k] / (2 * k * w ** (2 * k))
    return s + acc

def hurwitz(s, a, N=None, M=12):
    t = abs(s.imag)
    if N is None:
        N = int(t / 3) + 20
    z = sum(cmath.exp(-s * math.log(n + a)) for n in range(N))
    lN = math.log(N + a); NmS = cmath.exp(-s * lN)
    z += NmS * (N + a) / (s - 1) + NmS / 2
    poch = s
    for k in range(1, M + 1):
        if k > 1:
            poch = poch * (s + 2 * k - 3) * (s + 2 * k - 2)
        z += B2k[k] / math.factorial(2 * k) * poch * NmS * (N + a) ** (-(2 * k - 1))
    return z

def zeta_c(s):
    return hurwitz(s, 1.0)

def L4(s):
    """L(s, chi_4) = 4^{-s} (zeta(s,1/4) - zeta(s,3/4))"""
    return cmath.exp(-s * math.log(4)) * (hurwitz(s, 0.25) - hurwitz(s, 0.75))

def hardy_chi4(t):
    th = lgamma_c(0.75 + 0.5j * t).imag - 0.5 * t * math.log(PI / 4)
    return (cmath.exp(1j * th) * L4(0.5 + 1j * t)).real

def find_chi4_zeros(tmax, step=0.05):
    zs = []; t = 0.5; zp = hardy_chi4(t)
    while t < tmax:
        t2 = t + step; z2 = hardy_chi4(t2)
        if zp * z2 < 0:
            a, b, fa = t, t2, zp
            for _ in range(45):
                m = 0.5 * (a + b); fm = hardy_chi4(m)
                if fa * fm <= 0: b = m
                else: a, fa = m, fm
            zs.append(0.5 * (a + b))
        t, zp = t2, z2
    return zs

def load_zeta_zeros():
    return json.load(open(os.path.join(HERE, "zeros_zeta.json")))["zeros"]

def load_chi4_zeros(tmax=110.0):
    fn = os.path.join(HERE, "zeros_chi4.json")
    if os.path.exists(fn):
        d = json.load(open(fn))
        if d["tmax"] >= tmax:
            return [g for g in d["zeros"] if g < tmax]
    zs = find_chi4_zeros(tmax)
    json.dump({"tmax": tmax, "zeros": zs}, open(fn, "w"))
    return zs

def vonmangoldt_table(nmax):
    L = [0.0] * (nmax + 1); sieve = [True] * (nmax + 1)
    for p in range(2, nmax + 1):
        if sieve[p]:
            for m in range(p * p, nmax + 1, p): sieve[m] = False
            pk = p; lp = math.log(p)
            while pk <= nmax:
                L[pk] = lp; pk *= p
    return L

def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)

def sigma_table(k, N):
    S = [0] * (N + 1)
    for d in range(1, N + 1):
        dk = d ** k
        for m in range(d, N + 1, d):
            S[m] += dk
    return S

# ------------------------------------------------------------------ lattice counts r_D(m), m = |v|^2
def r_table(D, M):
    """list r[0..M] with r[m] = #{v in L_D : |v|^2 = m}, r[0] = 1"""
    r = [0] * (M + 1); r[0] = 1
    if D == 1:
        k = 1
        while k * k <= M:
            r[k * k] = 2; k += 1
    elif D == 2:
        for m in range(1, M + 1):
            r[m] = 4 * sum(chi4(d) for d in range(1, m + 1) if m % d == 0)
    elif D == 4:
        for m in range(1, M + 1):
            r[m] = 8 * sum(d for d in range(1, m + 1) if m % d == 0 and d % 4 != 0)
    elif D == 8:
        S = sigma_table(3, M // 2)
        for n in range(1, M // 2 + 1): r[2 * n] = 240 * S[n]
    elif D == 16:
        S = sigma_table(7, M // 2)
        for n in range(1, M // 2 + 1): r[2 * n] = 480 * S[n]
    else:
        raise ValueError(D)
    return r

def r_table_fast(D, M):
    """same as r_table but with sieve-style loops for D = 2, 4 (needed for M ~ 1e4)"""
    if D not in (2, 4):
        return r_table(D, M)
    r = [0] * (M + 1); r[0] = 1
    for d in range(1, M + 1):
        if D == 2: c = chi4(d); 
        else: c = d if d % 4 else 0
        if c == 0: continue
        for m in range(d, M + 1, d):
            r[m] += c
    mult = 4 if D == 2 else 8
    return [r[0]] + [mult * x for x in r[1:]]

def brute_r(D, M):
    """brute-force for D = 1, 2, 4 (and 8 via the E8 coordinate description, for small M) as an independent check"""
    from itertools import product
    cnt = [0] * (M + 1)
    R = int(math.isqrt(M)) + 1
    if D in (1, 2, 4):
        for v in product(range(-R, R + 1), repeat=D):
            m = sum(x * x for x in v)
            if m <= M: cnt[m] += 1
    elif D == 8:
        # E8 = D8+ : integer vectors with even sum, plus the same shifted by (1/2)^8 ; count |v|^2 = m
        # integer part
        from collections import Counter
        # dynamic programming on the number of coordinates, tracking (sum parity, norm)
        def counts(shift):
            # coordinates x_i in Z (shift=0) or Z+1/2 (shift=1); track (norm*4 integer, sum parity of 2*x_i ... ) via full enumeration of one coordinate
            vals = [x for x in range(-2 * R - 1, 2 * R + 2)]
            pts = []
            for x in vals:
                y = x * 2 if shift == 0 else x * 2 + 1   # y = 2*coordinate
                if y * y <= 4 * M: pts.append(y)
            # state: (sum of y, norm of y) with norm <= 4M
            st = Counter({(0, 0): 1})
            for _ in range(8):
                ns = Counter()
                for (s, nn), c in st.items():
                    for y in pts:
                        n2 = nn + y * y
                        if n2 <= 4 * M: ns[(s + y, n2)] += c
                st = ns
            return st
        for shift in (0, 1):
            st = counts(shift)
            for (s, nn), c in st.items():
                # sum of coordinates = s/2 must be an even integer  <=> s % 4 == 0
                if s % 4 == 0 and nn % 4 == 0 and nn // 4 <= M:
                    cnt[nn // 4] += c
    return cnt

# ------------------------------------------------------------------ Z_D(w) closed forms
def Z_closed(D, w):
    if D == 1: return 2 * zeta_c(2 * w)
    if D == 2: return 4 * zeta_c(w) * L4(w)
    if D == 4: return 8 * (1 - 4 ** (1 - w)) * zeta_c(w) * zeta_c(w - 1)
    if D == 8: return 240 * 2 ** (-w) * zeta_c(w) * zeta_c(w - 3)
    if D == 16: return 480 * 2 ** (-w) * zeta_c(w) * zeta_c(w - 7)

def Z_dirichlet(D, w, M=4000):
    r = r_table(D, M) if D in (1, 8, 16) else r_table_fast(D, M)
    return sum(r[m] * m ** (-w) for m in range(1, M + 1))

# ------------------------------------------------------------------ logarithmic derivative of Z_D :  Z'/Z (w) = a0 + sum_x a(x) x^{-w}
def logder_coeffs(D, X):
    """returns (a0, [(x, a(x))]) with x ranging over the positions (x = n for D=2,4,8,16 ; x = n^2 for D=1), x <= X"""
    Lm = vonmangoldt_table(int(X) + 1)
    out = {}
    if D == 1:
        n = 2
        while n * n <= X:
            if Lm[n]: out[n * n] = out.get(n * n, 0.0) - 2 * Lm[n]
            n += 1
        return 0.0, sorted(out.items())
    a0 = {2: 0.0, 4: 0.0, 8: -math.log(2), 16: -math.log(2)}[D]
    for n in range(2, int(X) + 1):
        if Lm[n] == 0.0: continue
        if D == 2: c = -Lm[n] * (1 + chi4(n))
        elif D == 4: c = -Lm[n] * (1 + n)
        elif D == 8: c = -Lm[n] * (1 + n ** 3)
        elif D == 16: c = -Lm[n] * (1 + n ** 7)
        if c != 0.0: out[n] = out.get(n, 0.0) + c
    if D == 4:      # d/dw log(1 - 4^{1-w}) = ln4 * 4^{1-w}/(1-4^{1-w}) = sum_{j>=1} ln4 * 4^j * (4^j)^{-w}
        j = 1
        while 4 ** j <= X:
            out[4 ** j] = out.get(4 ** j, 0.0) + math.log(4) * 4 ** j
            j += 1
    return a0, sorted(out.items())

def zero_positions(D, tmax_chi=110.0):
    """list of w = sigma + i t, t > 0 (each zero of Lam_D with Im > 0, with multiplicity 1; its mirror -t is added by taking 2 Re)"""
    zz = load_zeta_zeros()
    pos = []
    if D == 1:
        pos += [(0.25 + 0.5j * g, "zeta/2") for g in zz]
    elif D == 2:
        pos += [(0.5 + 1j * g, "zeta") for g in zz]
        pos += [(0.5 + 1j * g, "L(chi4)") for g in load_chi4_zeros(tmax_chi) if g < tmax_chi]
    elif D == 4:
        pos += [(0.5 + 1j * g, "zeta") for g in zz]
        pos += [(1.5 + 1j * g, "zeta(w-1)") for g in zz]
        k = 1
        while PI * k / math.log(2) < 300:
            pos.append((1.0 + 1j * PI * k / math.log(2), "4-factor")); k += 1
    elif D == 8:
        pos += [(0.5 + 1j * g, "zeta") for g in zz]
        pos += [(3.5 + 1j * g, "zeta(w-3)") for g in zz]
    elif D == 16:
        pos += [(0.5 + 1j * g, "zeta") for g in zz]
        pos += [(7.5 + 1j * g, "zeta(w-7)") for g in zz]
        # real zeros of Lam_16: zeta(w-7) trivial zeros at w = 7-2j are NOT cancelled by Gamma(w) poles when w > 0 ; w=1 is cancelled by the pole of zeta(w)
        pos += [(3.0 + 0j, "trivial(zeta(w-7))"), (5.0 + 0j, "trivial(zeta(w-7))")]
    return pos

# ------------------------------------------------------------------ Bessel K (for the dual profile G of the Matern family)
def besselK(nu, z, h=0.04):
    s = 0.5 * math.exp(-z) * 1.0   # j = 0 term with weight h/2 handled below
    tot = 0.5 * math.exp(-z)
    j = 1
    while True:
        t = j * h
        ex = -z * math.cosh(t) + nu * t
        if ex < -745 and t > nu:   # cosh(nu t) <= e^{nu t}
            break
        tot += 0.5 * (math.exp(-z * math.cosh(t) + nu * t) + math.exp(-z * math.cosh(t) - nu * t))
        j += 1
        if j > 4000: break
    return h * tot
