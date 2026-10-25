# R_k on the constructed photon levels (photonLevel j), from level_M_eq:
#   R_j(s) = L(s)(1 + j^{-s}) + Λ(s-1)/(j G(s)) + 6 C_j(s)/(G(s) j^{s/2}),  G(s) = (√3/2π)^s Γ(s),  0<Re s<2, s≠1.
import mpmath as mp, math
DPS = 22
mp.mp.dps = DPS
b0 = mp.mpf(1)/6
NMAX = 400
r = [0]*(NMAX+1)
R_ = int(math.isqrt(4*NMAX))+2
for x in range(-R_, R_+1):
    for y in range(-R_, R_+1):
        n = x*x - x*y + y*y
        if n <= NMAX: r[n] += 1
b = [mp.mpf(v)/6 for v in r]
c = 2*mp.pi/mp.sqrt(3)
eps = mp.mpf(10)**(-DPS-8)
def theta_raw(t):
    s = mp.mpf(0)
    for n in range(NMAX+1):
        if b[n] == 0: continue
        e = mp.exp(-c*n*t)
        s += b[n]*e
        if e < eps: break
    return s
def theta(t):
    return theta_raw(t) if t >= 1 else theta_raw(1/t)/t
def psi(t): return theta(t) - b0 - b0/t
def C(j, s):
    sj = mp.sqrt(j)
    T = 14*sj                              # beyond T, ψ(t/√j)ψ(t√j) = b0²/t² to working precision
    f = lambda t: psi(t/sj)*psi(t*sj)*(t**(s-1) + t**(1-s))
    pts = [1] + [p for p in [1.5, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512] if p < T] + [T]
    head = mp.quad(f, pts)
    tail = b0**2*(T**(s-2)/(2-s) + T**(-s)/s)
    return head + tail
def G(s): return (mp.sqrt(3)/(2*mp.pi))**s*mp.gamma(s)
def Lfun(s): return mp.zeta(s)*mp.dirichlet(s, [0, 1, -1])
def Lam(s): return G(s)*Lfun(s)
def R(j, s, cache=None):
    s = mp.mpc(s)
    if cache is not None and s in cache: Ls, Gs, Lm1 = cache[s]
    else: Ls, Gs, Lm1 = Lfun(s), G(s), Lam(2 - s)       # Λ(s−1) = Λ(2−s)
    return Ls*(1 + mp.mpf(j)**(-s)) + Lm1/(j*Gs) + 6*C(j, s)/(Gs*mp.mpf(j)**(s/2))
