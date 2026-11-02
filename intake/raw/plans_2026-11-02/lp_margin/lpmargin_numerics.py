#!/usr/bin/python3
"""
lp_margin numerics (stdlib only).  Tom: "there has to be something that unlocks here", "go for it".

Question: is the Lax-Phillips decay-rate-1/4 margin form Q the Weil form W in disguise?

Model (Beurling-Lax / Lax-Phillips): K = H^2(Re w>0) ominus Theta H^2, Theta(w) = phi(1/2+w)(w-1/2)/(w+1/2),
zeros of Theta = rho/2 (rho = nontrivial zeros of zeta).  Resonance states k_j = 1/(w + conj(w_j)), w_j = rho_j/2,
<k_i,k_j> = 1/(w_j + conj(w_i)).  Generator of Z = T*: B k_j = -conj(w_j) k_j.

Sections computed here:
  0  zeros of zeta (Euler-Maclaurin + sign changes of Z(t)); sanity values
  1  explicit formula check:  sum_gamma Phi(gamma) = Phi(i/2)+Phi(-i/2) + (1/2pi) int Phi k - 2 sum Lambda(n)n^{-1/2} h(log n)
     (Phi = FT of h, k = Re psi(1/4+i tau/2) - log pi);  and  W(g) = sum_rho ghat(gamma)^2  (the sealed weilForm, x = infinity)
  2  resonance-state family f_g = sum_j ghat(gamma_j) k_j :  W (diagonal / Bohr), E (LP energy / Abel-Gram), F (cusp flux)
     Q = F/2 - E/4  (the literal margin form), ratios Q/W, E/W
  3  spectral projection norms kappa_j = 1/(2 Re w_j |Theta'(w_j)|) from zeta/Gamma, versus finite Blaschke products;
     growth ~ sqrt(gamma)/|zeta'(rho)|; |Theta| vs Blaschke check
  4  largest Gram eigenvalue (power iteration) of the Poisson-Cauchy matrix on the first N zero pairs
"""
import cmath, math, sys
from fractions import Fraction

PI = math.pi
# ---------- Bernoulli numbers
def bernoulli(nmax):
    B = [Fraction(0)] * (nmax + 1)
    B[0] = Fraction(1)
    for m in range(1, nmax + 1):
        B[m] = -sum(math.comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)
    return B
BN = bernoulli(40)
B2k = [float(BN[2 * k]) for k in range(0, 20)]

# ---------- complex log-gamma and digamma (Re z > 0), Stirling after a shift
def lgamma_c(z, shift=14):
    acc = 0j
    w = z
    for _ in range(shift):
        acc -= cmath.log(w)
        w += 1
    s = (w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2 * PI)
    for k in range(1, 9):
        s += B2k[k] / (2 * k * (2 * k - 1) * w ** (2 * k - 1))
    return s + acc

def digamma_c(z, shift=14):
    acc = 0j
    w = z
    for _ in range(shift):
        acc -= 1 / w
        w += 1
    s = cmath.log(w) - 1 / (2 * w)
    for k in range(1, 9):
        s -= B2k[k] / (2 * k * w ** (2 * k))
    return s + acc

# ---------- zeta by Euler-Maclaurin, with derivative
def zeta_em(s, deriv=False, M=12):
    t = abs(s.imag)
    N = int(t / 3) + 15
    logs = [math.log(n) for n in range(1, N + 1)]
    z = sum(cmath.exp(-s * logs[n - 1]) for n in range(1, N))
    lN = logs[N - 1]
    NmS = cmath.exp(-s * lN)             # N^{-s}
    z += NmS * N / (s - 1) + NmS / 2
    # EM tail
    c = 1 + 0j      # running product s(s+1)...(s+2k-2)
    prod = s
    term_list = []
    # k=1: B2/2! * s * N^{-s-1}
    tail = 0j
    poch = s
    for k in range(1, M + 1):
        if k > 1:
            poch = poch * (s + 2 * k - 3) * (s + 2 * k - 2)
        ck = B2k[k] / math.factorial(2 * k) * poch
        tail += ck * NmS * N ** (-(2 * k - 1))
    z += tail
    if not deriv:
        return z
    dz = -sum(logs[n - 1] * cmath.exp(-s * logs[n - 1]) for n in range(1, N))
    dz += -lN * NmS * N / (s - 1) - NmS * N / (s - 1) ** 2 - lN * NmS / 2
    poch = s
    dtail = 0j
    for k in range(1, M + 1):
        if k > 1:
            poch = poch * (s + 2 * k - 3) * (s + 2 * k - 2)
        ck = B2k[k] / math.factorial(2 * k) * poch
        dlog = sum(1 / (s + j) for j in range(0, 2 * k - 1))
        Nk = N ** (-(2 * k - 1))
        dtail += ck * Nk * NmS * (dlog - lN)
    return z, dz + dtail

def theta_rs(t):
    return lgamma_c(0.25 + 0.5j * t).imag - 0.5 * t * math.log(PI)

def Zfun(t):
    z = zeta_em(0.5 + 1j * t)
    return (cmath.exp(1j * theta_rs(t)) * z).real

def find_zeros(tmax, step=0.1):
    zs = []
    t = 10.0
    zp = Zfun(t)
    while t < tmax:
        t2 = t + step
        z2 = Zfun(t2)
        if zp * z2 < 0:
            a, b, fa = t, t2, zp
            for _ in range(45):
                m = 0.5 * (a + b)
                fm = Zfun(m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            zs.append(0.5 * (a + b))
        t, zp = t2, z2
    return zs

# ---------- von Mangoldt
def vonmangoldt_table(nmax):
    L = [0.0] * (nmax + 1)
    sieve = [True] * (nmax + 1)
    for p in range(2, nmax + 1):
        if sieve[p]:
            for m in range(p * p, nmax + 1, p):
                sieve[m] = False
            pk = p
            lp = math.log(p)
            while pk <= nmax:
                L[pk] = lp
                pk *= p
    return L

def simpson(f, a, b, n):
    if n % 2: n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3

out = []
def P(*a):
    line = " ".join(str(x) for x in a)
    print(line); out.append(line)
    sys.stdout.flush()

# =====================================================================
P("== 0. zeros of zeta")
import os
NZ_T = float(os.environ.get("NZT", "700"))
zeros = find_zeros(NZ_T)
P("number of zeros with 0<gamma<%g: %d  (Riemann-von Mangoldt N(T)=%.1f)" % (NZ_T, len(zeros),
   NZ_T / (2 * PI) * math.log(NZ_T / (2 * PI * math.e)) + 7 / 8))
for j in (1, 2, 3, 10, 50, 100, 200, 300):
    if j <= len(zeros):
        P("  gamma_%d = %.9f" % (j, zeros[j - 1]))
P("  known: gamma_1=14.134725142 gamma_10=49.773832478 gamma_100=236.524229666")
gam = zeros
ALL = [-g for g in reversed(gam)] + gam           # all ordinates, both signs

# =====================================================================
P("\n== 1. explicit formula check (Gaussian windows g(t)=exp(-t^2/2s^2) cos(Tt), Phi = ghat cos(u tau))")
LAM = vonmangoldt_table(400000)

def ghat(tau, s, T):
    a = s * math.sqrt(2 * PI) / 2
    return a * (math.exp(-s * s * (tau - T) ** 2 / 2) + math.exp(-s * s * (tau + T) ** 2 / 2))

def ghat_c(tau, s, T):
    a = s * math.sqrt(2 * PI) / 2
    return a * (cmath.exp(-s * s * (tau - T) ** 2 / 2) + cmath.exp(-s * s * (tau + T) ** 2 / 2))

def gfun(t, s, T):
    return math.exp(-t * t / (2 * s * s)) * math.cos(T * t)

def kfun(tau):
    return digamma_c(0.25 + 0.5j * tau).real - math.log(PI)

def explicit_linear(s, T, u):
    """sum_gamma Phi(gamma) with Phi = ghat*cos(u tau), h(t)=(g(t+u)+g(t-u))/2; zeros side vs prime side."""
    Phi = lambda tau: ghat(tau, s, T) * math.cos(u * tau)
    zero_side = sum(Phi(g) for g in ALL)
    Phic = lambda tau: ghat_c(tau, s, T) * cmath.cos(u * tau)
    pole = (Phic(0.5j) + Phic(-0.5j)).real
    lo, hi = max(0, T - 12 / s) , T + 12 / s
    # integrate over tau in R: Phi even; use [0,hi] doubled when T-12/s < 0, else both bumps
    if T - 12 / s <= 0:
        arch = 2 * simpson(lambda x: Phi(x) * kfun(x), 0, hi + 1, 4000) / (2 * PI)
    else:
        arch = 2 * simpson(lambda x: Phi(x) * kfun(x), lo, hi, 4000) / (2 * PI)
    h = lambda t: 0.5 * (gfun(t + u, s, T) + gfun(t - u, s, T))
    nmax = int(math.exp(min(u + 12 * s, 12.6)))
    prime = sum(LAM[n] / math.sqrt(n) * h(math.log(n)) for n in range(2, min(nmax, 400000) + 1))
    return zero_side, pole, arch, prime, pole + arch - 2 * prime

for (s, T, u) in [(1.0, 0.0, 0.0), (1.0, 0.0, 1.0), (1.0, 20.0, 0.0), (0.6, 30.0, 0.7), (0.5, 50.0, 1.5), (0.4, 60.0, 2.0)]:
    zs, pole, arch, prime, rhs = explicit_linear(s, T, u)
    P("  s=%.2f T=%5.1f u=%.2f : sum_gamma Phi = % .8f   pole % .6f + arch % .6f - 2 primes % .6f = % .8f   diff %.1e"
      % (s, T, u, zs, pole, arch, 2 * prime, rhs, zs - rhs))

def A_g(t, s, T):
    # autocorrelation of g(w)=exp(-w^2/2s^2)cos(Tw):  A(t) = int g(w) g(w+t) dw
    # g(w)g(w+t) = e^{-(2v^2 + t^2/2)/2s^2} (cos(2Tv) + cos(Tt))/2,  v = w + t/2
    return 0.5 * s * math.sqrt(PI) * math.exp(-t * t / (4 * s * s)) * (math.exp(-s * s * T * T) + math.cos(T * t))

# the closed form above is checked numerically against direct quadrature
def A_g_quad(t, s, T):
    return simpson(lambda w: gfun(w, s, T) * gfun(w + t, s, T), -12 * s - abs(t), 12 * s + abs(t), 6000)

for (s, T, t) in [(0.7, 3.0, 0.4), (1.0, 10.0, 1.3)]:
    P("  A_g closed form vs quadrature (s=%.1f,T=%.0f,t=%.1f): %.10f %.10f" % (s, T, t, A_g(t, s, T), A_g_quad(t, s, T)))

def weil_W(s, T):
    M0 = simpson(lambda w: gfun(w, s, T) * math.exp(-w / 2), -12 * s, 12 * s, 8000)
    lo, hi = max(0.0, T - 12 / s), T + 12 / s
    if T - 12 / s <= 0:
        lo = 0.0
    arch = simpson(lambda x: ghat(x, s, T) ** 2 * kfun(x), lo, hi, 6000) / PI
    nmax = int(math.exp(min(12 * s, 12.6)))
    prime = sum(LAM[n] / math.sqrt(n) * A_g(math.log(n), s, T) for n in range(2, min(nmax, 400000) + 1))
    return 2 * M0 ** 2 + arch - 2 * prime, 2 * M0 ** 2, arch, 2 * prime

P("  W(g) := 2 M0^2 + (1/pi) int_0^inf ghat^2 k - 2 sum Lambda(n) n^{-1/2} A_g(log n)   versus   sum_gamma ghat(gamma)^2")
for (s, T) in [(1.0, 0.0), (0.7, 14.0), (0.6, 25.0), (0.5, 40.0), (0.4, 60.0)]:
    W, a, b, c = weil_W(s, T)
    zsum = sum(ghat(g, s, T) ** 2 for g in ALL)
    P("  s=%.2f T=%5.1f : W = % .8f (poles %.5f arch % .5f primes %.5f)   sum_rho ghat^2 = % .8f   diff %.1e"
      % (s, T, W, a, b, -c, zsum, W - zsum))

# =====================================================================
P("\n== 2. resonance-state family f_g = sum_j ghat(gamma_j) k_j  (w_j = 1/4 + i gamma_j/2)")
P("  D = W = sum c_j^2 (diagonal, Bohr mean of |y|^2 e^{s/2}), E = ||f||^2 = sum c_i c_j 2/(1+(gi-gj)^2) (LP energy, Abel Gram),")
P("  F = (sum c_j)^2 (cusp flux = square of the Weil linear functional), Q = F/2 - E/4 (literal margin form)")
P("  s     T     D=W          E            E/D      F            Q            Q/D      #zeros in window")
rows = []
for s in (0.25, 0.5, 1.0, 2.0):
    for T in (0.0, 20.0, 50.0, 100.0, 200.0, 300.0):
        c = [ghat(g, s, T) for g in ALL]
        D = sum(x * x for x in c)
        idx = [i for i, x in enumerate(c) if abs(x) > 1e-9]
        E = 0.0
        for i in idx:
            gi = ALL[i]; ci = c[i]
            for j in idx:
                d = gi - ALL[j]
                E += ci * c[j] * 2.0 / (1.0 + d * d)
        F = sum(c) ** 2
        Q = 0.5 * F - 0.25 * E
        nwin = sum(1 for i in idx if abs(ghat(ALL[i], s, T)) > 0.5 * max(c))
        P("  %-5.2f %-5.0f %-12.6g %-12.6g %-8.3f %-12.6g % -12.6g % -9.3f %d" % (s, T, D, E, E / D if D else float('nan'), F, Q, Q / D if D else float('nan'), nwin))
        rows.append((s, T, D, E, F, Q))

# =====================================================================
P("\n== 3. spectral-projection norms kappa_j = 1/(2 Re w_j |Theta'(w_j)|)")
P("  true:  kappa_j = pi^{-1/2} |Gamma(3/4+i y)/Gamma(1/4+i y)| |zeta(3/2+i gamma)| / (|b(w_j)| |zeta'(rho_j)|),  y = gamma/2,")
P("         b(w)=(w-1/2)/(w+1/2)  (removes the pole of phi at s=1).   Blaschke: kappa^(N)_j = prod_{i!=j} |w_j+conj(w_i)|/|w_j-w_i|")
def kappa_true(g):
    rho = 0.5 + 1j * g
    y = g / 2
    lg34 = lgamma_c(0.75 + 1j * y).real
    lg14 = lgamma_c(0.25 + 1j * y).real
    z32 = abs(zeta_em(1.5 + 1j * g))
    zd = abs(zeta_em(rho, deriv=True)[1])
    wj = 0.25 + 0.5j * g
    bj = abs((wj - 0.5) / (wj + 0.5))
    return PI ** -0.5 * math.exp(lg34 - lg14) * z32 / (bj * zd), zd, z32

def kappa_blaschke(j, pts):
    wj = pts[j]
    p = 1.0
    for i, wi in enumerate(pts):
        if i != j:
            p *= abs(wj + wi.conjugate()) / abs(wj - wi)
    return p

NB = min(150, len(zeros))
ptsB = [0.25 + 0.5j * g for g in ALL if abs(g) <= zeros[NB - 1] + 1e-9]
P("  Blaschke section: first %d zero pairs (%d points)" % (NB, len(ptsB)))
P("  j    gamma_j      kappa_true    kappa^(N)     |zeta'(rho)|  |zeta(3/2+ig)|  sqrt(gamma/2)")
kap = []
for j in [j for j in (1, 2, 3, 5, 10, 20, 40, 60, 80, 100, 120, 140) if j <= NB]:
    g = zeros[j - 1]
    kt, zd, z32 = kappa_true(g)
    ib = ptsB.index(0.25 + 0.5j * g)
    kb = kappa_blaschke(ib, ptsB)
    P("  %-4d %-12.6f %-13.5f %-13.5f %-13.5f %-14.5f %.3f" % (j, g, kt, kb, zd, z32, math.sqrt(g / 2)))
P("  kappa_true over zeros 1..%d : " % min(len(zeros), 400))
ks = []
for j in range(len(zeros)):
    kt = kappa_true(zeros[j])[0]
    ks.append(kt)
for lo, hi in [(0, 10), (10, 50), (50, 100), (100, 200), (200, 300), (300, 400), (400, len(zeros))]:
    if lo < len(zeros):
        seg = ks[lo:hi]
        P("   zeros %3d-%3d (gamma %.0f-%.0f): min %.3f  mean %.3f  max %.3f   mean kappa / sqrt(gamma/2) = %.3f"
          % (lo + 1, min(hi, len(zeros)), zeros[lo], zeros[min(hi, len(zeros)) - 1], min(seg), sum(seg) / len(seg), max(seg),
             sum(k / math.sqrt(zeros[lo + i] / 2) for i, k in enumerate(seg)) / len(seg)))

# |Theta| versus the Blaschke product (identification Theta = B up to phase)
def phi_c(s):
    # Lambda(z) = pi^{-z/2} Gamma(z/2) zeta(z)
    def Lam(z):
        return cmath.exp(-z / 2 * math.log(PI) + lgamma_c(z / 2)) * zeta_em(z)
    return Lam(2 * s - 1) / Lam(2 * s)

P("  |Theta(w)| = |phi(1/2+w)||w-1/2|/|w+1/2|  versus |B_N(w)|, Blaschke product over %d points:" % len(ptsB))
for w0 in (1.0, 2.0, 1 + 3j, 0.75 + 20j):
    s0 = 0.5 + w0
    # Lambda(2s-1) with Re(2 s - 1) = 2 Re w0 >= 1.5 > 0 : fine, but Lambda(2s) uses zeta at Re > 2
    th = abs(phi_c(s0)) * abs((w0 - 0.5) / (w0 + 0.5))
    bp = 1.0
    for wj in ptsB:
        bp *= abs(w0 - wj) / abs(w0 + wj.conjugate())
    P("   w=%-12s |Theta| = %.6f   |B_N| = %.6f   ratio %.4f" % (str(w0), th, bp, bp / th))

# =====================================================================
P("\n== 4. largest eigenvalue of the Poisson-Cauchy Gram (Hermitian G_ij = 2/(1+i(g_i-g_j))) by power iteration")
def gram_lmax(pts, iters=300):
    n = len(pts)
    v = [1.0 + 0j] * n
    lam = 0
    for _ in range(iters):
        nv = [sum(2.0 / (1 + 1j * (pts[i] - pts[j])) * v[j] for j in range(n)) for i in range(n)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in nv))
        lam = nrm / math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nrm for x in nv]
    return lam
P("  N(pairs)  gamma_N    lambda_max(G)   2*pi*density*... = log(gamma_N/2pi)+? ")
for N in (5, 10, 20, 40, 80):
    pts = [-g for g in reversed(zeros[:N])] + zeros[:N]
    lm = gram_lmax(pts, 120)
    P("  %-8d %-10.3f %-14.4f  (log(gamma_N/2pi) = %.3f)" % (N, zeros[N - 1], lm, math.log(zeros[N - 1] / (2 * PI))))


# =====================================================================
P("\n== 5. a genuine window with zero cusp flux: ghat = G_T - lam G_T2 with sum c = 0  (so Q = -E/4 < 0 while W > 0)")
for (s_, T1, T2) in [(0.5, 50.0, 100.0), (0.5, 30.0, 60.0), (1.0, 50.0, 80.0)]:
    c1 = [ghat(g, s_, T1) for g in ALL]; c2 = [ghat(g, s_, T2) for g in ALL]
    lam = sum(c1) / sum(c2)
    c = [a - lam * b for a, b in zip(c1, c2)]
    D = sum(x * x for x in c)
    idx = [i for i, x in enumerate(c) if abs(x) > 1e-9]
    E = sum(c[i] * c[j] * 2.0 / (1.0 + (ALL[i] - ALL[j]) ** 2) for i in idx for j in idx)
    F = sum(c) ** 2
    P("  s=%.1f T=%.0f,%.0f lam=% .4f : W=D=%.6f  E=%.6f  F=%.2e  Q=F/2-E/4=% .6f  Q/W=% .4f" % (s_, T1, T2, lam, D, E, F, 0.5 * F - 0.25 * E, (0.5 * F - 0.25 * E) / D))

P("\n== 6. Abel mean vs Bohr mean of |W_g(u)|^2, W_g(u) = sum_j c_j cos(gamma_j u) = explicit formula at the translate g(.+-u)")
for (s_, T_) in [(0.5, 50.0), (0.25, 100.0), (1.0, 50.0)]:
    c = [ghat(g, s_, T_) for g in ALL]
    idx = [i for i, x in enumerate(c) if abs(x) > 1e-9]
    D = sum(x * x for x in c)
    E = sum(c[i] * c[j] * 2.0 / (1.0 + (ALL[i] - ALL[j]) ** 2) for i in idx for j in idx)
    def Wu(u):
        return sum(c[i] * math.cos(ALL[i] * u) for i in idx)
    n = 30000; U = 30.0; h = U / n
    abel = 2 * sum(math.exp(-(k + 0.5) * h) * Wu((k + 0.5) * h) ** 2 for k in range(n)) * h
    n2 = 60000; S = 600.0; h2 = S / n2
    bohr = sum(Wu((k + 0.5) * h2) ** 2 for k in range(n2)) * h2 / S
    P("  s=%.2f T=%.0f : E = %.6f vs 2 int e^{-u} W_g(u)^2 du = %.6f ;  D = W = %.6f vs Bohr mean (1/S) int_0^S W_g^2 (S=600) = %.6f ; E/D = %.3f" % (s_, T_, E, abel, D, bohr, E / D))

P("\n== 7. archimedean part of -phi'/phi on the unitary line splits as even + odd Heisenberg kernels + 2 log 2")
P("   2 Re psi(1/2+ir) - 2 log pi   vs   [Re psi(1/4+ir/2) - log pi] + [Re psi(3/4+ir/2) - log pi] + 2 log 2")
for r in (0.0, 1.0, 5.0, 20.0, 100.0):
    lhs = 2 * digamma_c(0.5 + 1j * r).real - 2 * math.log(PI)
    k_even = digamma_c(0.25 + 0.5j * r).real - math.log(PI)
    k_odd = digamma_c(0.75 + 0.5j * r).real - math.log(PI)
    P("   r=%6.1f : %.10f   %.10f   (k_even=%.6f k_odd=%.6f)" % (r, lhs, k_even + k_odd + 2 * math.log(2), k_even, k_odd))

P("\n== 8. phi'/phi = psi(s-1/2) - psi(s) - 2 sum Lambda(n)(n-1) n^{-2s}  for Re s > 1  (finite-difference check)")
for s0 in (1.3 + 0.7j, 2.0 + 0j, 1.1 - 3j):
    hh = 1e-5
    ld = (phi_c(s0 + hh) - phi_c(s0 - hh)) / (2 * hh) / phi_c(s0)
    rhs = digamma_c(s0 - 0.5) - digamma_c(s0) - 2 * sum(LAM[n] * (n - 1) * n ** (-2 * s0) for n in range(2, 400001))
    P("   s=%-12s phi'/phi = %.9f%+.9fi    formula = %.9f%+.9fi   |diff| = %.1e" % (str(s0), ld.real, ld.imag, rhs.real, rhs.imag, abs(ld - rhs)))

open("/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-02/lp_margin/numerics_output.txt", "w").write("\n".join(out) + "\n")
