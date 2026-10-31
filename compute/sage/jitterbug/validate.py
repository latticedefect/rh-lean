"""validate (registered V1-V4: compute/receipts/2026-10-30_jitterbug/proposal.md).  Usage: sage -python validate.py <out.txt>"""
import sys, os, math, time
import numpy as np
import mpmath as mp
from scipy.special import psi, gamma as sgamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jb_core import *

OUT = open(sys.argv[1], 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True); OUT.write(s + '\n'); OUT.flush()

def vonmangoldt(N):
    L = np.zeros(N + 1)
    for p in range(2, N + 1):
        if all(p % q for q in range(2, int(p ** .5) + 1)):
            pk = p
            while pk <= N:
                L[pk] = math.log(p); pk *= p
    return L

def chi(D, n):
    r = 1; m = n; p = 2
    while m > 1:
        if m % p == 0:
            e = 0
            while m % p == 0: m //= p; e += 1
            if p == 2:
                l = 0 if D % 2 == 0 else (1 if D % 8 == 1 else -1)
            else:
                v = pow(D % p, (p - 1) // 2, p); l = 0 if v == 0 else (1 if v == 1 else -1)
            r *= l ** e
        p += 1
    return r

POINTS = [(1, 0.0, -4, 4), (1, 1.0, -3, 3), (2, 0.0, -8, 8), (2, 1.0, -7, 7)]   # (c, t, D, q)

# ---------------- V1
P('== V1: Lambda_Q (general-value code) vs integer divisor recursion and Lambda(n)(1+chi_D(n)); a = 2.5')
a = 2.5
for (c, t, D, q) in POINTS:
    L = lam_general(c, t, a)
    U, Lam = L['U'], L['Lam']
    isint = np.max(np.abs(U - np.round(U)))
    N = int(math.floor(math.exp(2 * a)))
    # integer b(n)
    V, r = L['V'], L['r']
    b = np.zeros(N + 1)
    for v, rr in zip(V, r):
        if abs(v - round(v)) < 1e-9 and 1 <= round(v) <= N: b[int(round(v))] = rr / r[0]
    LamI = np.zeros(N + 1)
    for n in range(2, N + 1):
        LamI[n] = b[n] * math.log(n) - sum(LamI[d] * b[n // d] for d in range(2, n) if n % d == 0)
    LamG = np.zeros(N + 1)
    for u_, l_ in zip(U, Lam): LamG[int(round(u_))] = l_
    vm = vonmangoldt(N)
    LamA = np.array([0.0] + [vm[n] * (1 + chi(D, n)) for n in range(1, N + 1)])
    # also check Q's own b(n) = sum_{d|n} chi(d)
    bA = np.array([0.0] + [sum(chi(D, d) for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)])
    P(f'  D={D:3d}  |U|={len(U)}  max|U-int|={isint:.1e}  max|LamG-LamI|={np.max(np.abs(LamG-LamI)):.2e}  max|LamG-Lam(1+chi)|={np.max(np.abs(LamG-LamA)):.2e}'
      f'  max|b-sum chi|={np.max(np.abs(b[1:]-bA[1:])):.1e}  r_min={int(L["rmin"])}')

# ---------------- V2
P('== V2: W_Z (general code) vs W_zeta + W_L(chi_D); a = 1.5, J = 40')
a, J = 1.5, 40
w, wts_w, Phi, Gram = window_basis(a, J)
tau, wts_t = tau_grid()
X = math.exp(2 * a); N = int(math.floor(X)) if X != math.floor(X) else int(X) - 1
vm = vonmangoldt(N)
def prime_int(wt):
    s = np.zeros_like(tau)
    for n in range(2, N + 1):
        if vm[n] * wt(n) != 0: s += vm[n] * wt(n) / math.sqrt(n) * np.cos(tau * math.log(n))
    return s
for (c, t, D, q) in POINTS:
    L = lam_general(c, t, a)
    mZ = kernel_epstein(tau, D) - 2 * prime_sum(L['U'], L['Lam'], tau)
    WZ, _ = form_matrix(mZ, w, wts_w, Phi, tau, wts_t)
    kz = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    Wz, _ = form_matrix(kz - 2 * prime_int(lambda n: 1.0), w, wts_w, Phi, tau, wts_t)
    kl = math.log(q / math.pi) + psi(0.75 + 0.5j * tau).real
    Wl, _ = form_matrix(kl - 2 * prime_int(lambda n: chi(D, n)), w, wts_w, Phi, tau, wts_t, pole=False)
    kk = kernel_epstein(tau, D) - (kz + kl)
    P(f'  D={D:3d}  max|W_Z-W_zeta-W_L|={np.max(np.abs(WZ-Wz-Wl)):.2e}  (max|W_Z|={np.max(np.abs(WZ)):.2e})  max|k_Z-k_zeta-k_L|={np.max(np.abs(kk)):.1e}')

# ---------------- V3, V4
def theta(c, t, y, N=24):
    m, n = np.meshgrid(np.arange(-N, N + 1), np.arange(-N, N + 1), indexing='ij')
    Q = m * m + t * m * n + c * n * n
    sq = math.sqrt(abs(disc(c, t)))
    return np.exp(-2 * math.pi * np.multiply.outer(y, Q) / sq).sum(axis=(-1, -2))

def Lam_theta_s(c, t, s, nq=600, Umax=math.log(30)):
    x, wq = np.polynomial.legendre.leggauss(nq)
    u = (x + 1) / 2 * Umax; wu = wq / 2 * Umax
    y = np.exp(u)
    th = theta(c, t, y) - 1
    return np.sum(wu * th * (y ** s + y ** (1 - s))) + 1 / (s - 1) - 1 / s

P('== V3: normalisation of A and the functional equation at generic t (path A t=0.3, path B t=0.55)')
for (c, t) in [(1, 0.3), (2, 0.55)]:
    D = disc(c, t); Aa = math.sqrt(abs(D)) / (2 * math.pi)
    y0 = 0.7
    P(f'  c={c} t={t}: Theta(1/y)=y Theta(y) check at y=0.7: {theta(c,t,np.array(1/y0),N=60)/ (y0*theta(c,t,np.array(y0),N=60)) - 1:.2e}')
    s = 2 + 3j
    Xc = 6.0e4
    V, r = lattice_values(c, t, Xc)
    Zs = np.sum(r * V ** (-s)) + (2 * math.pi / math.sqrt(abs(D))) * Xc ** (1 - s) / (s - 1)
    lhs = Aa ** s * complex(sgamma(s)) * Zs
    rhs = Lam_theta_s(c, t, s)
    P(f'    s=2+3i: A^s Gamma(s) Z_direct = {lhs:.10f}   theta-integral = {rhs:.10f}   rel diff {abs(lhs-rhs)/abs(rhs):.1e}')
    s2 = 0.3 + 1.7j
    P(f'    Lambda(s)-Lambda(1-s) at s=0.3+1.7i: {abs(Lam_theta_s(c,t,s2)-Lam_theta_s(c,t,1-s2)):.1e}  (|Lambda|={abs(Lam_theta_s(c,t,s2)):.3e})')

def Lam_line(c, t, taus, nq=3500, Umax=math.log(30)):
    x, wq = np.polynomial.legendre.leggauss(nq)
    u = (x + 1) / 2 * Umax; wu = wq / 2 * Umax
    f = (theta(c, t, np.exp(u)) - 1) * np.exp(u / 2) * wu
    out = np.empty(len(taus))
    for i in range(0, len(taus), 2000):
        tt = taus[i:i + 2000]
        out[i:i + 2000] = 2 * (np.cos(np.outer(tt, u)) @ f) - 1 / (tt ** 2 + 0.25)
    return out

def line_nodes(c, t, nq=3500, Umax=math.log(30)):
    x, wq = np.polynomial.legendre.leggauss(nq)
    u = (x + 1) / 2 * Umax; wu = wq / 2 * Umax
    return u, (theta(c, t, np.exp(u)) - 1) * np.exp(u / 2) * wu

def eval_line(nodes, taus):
    u, f = nodes
    out = np.empty(len(taus))
    for i in range(0, len(taus), 2000):
        tt = taus[i:i + 2000]
        out[i:i + 2000] = 2 * (np.cos(np.outer(tt, u)) @ f) - 1 / (tt ** 2 + 0.25)
    return out

def real_zeros(c, t):
    nodes = line_nodes(c, t)
    grid = np.arange(0.0025, 100.0, 0.005)
    f = eval_line(nodes, grid)
    sc = np.flatnonzero(f[:-1] * f[1:] < 0)
    lo, hi = grid[sc], grid[sc + 1]
    for _ in range(35):
        mid = (lo + hi) / 2
        left = eval_line(nodes, lo) * eval_line(nodes, mid) <= 0
        hi = np.where(left, mid, hi); lo = np.where(left, lo, mid)
    return (lo + hi) / 2

P('== V4: explicit formula at generic t: W[j,j] (general code) against 2 sum_{gamma>0, real zeros} ghat_j(gamma)^2')
P('   (theta-integral loses all digits above tau ~ 19, Lambda ~ e^{-pi tau/2}: the zero list is complete only up to tc; expected missing weight')
P('    = 2 int_{tc}^{T} ghat_j^2 rho dtau with rho = (1/pi) log(tau sqrt|D|/(2 pi)))')
J = 6
tau, wts_t = tau_grid()
for (c, t) in [(1, 0.0), (1, 0.3), (2, 0.55)]:
    D = disc(c, t)
    zeros = real_zeros(c, t)
    tc = zeros[-1]
    P(f'  c={c} t={t}: real sign changes on (0,100]: {len(zeros)}; first zeros {np.round(zeros[:6],4).tolist()}; list complete up to tc = {tc:.3f}')
    for a in (1.5, 2.5):
        w, wts_w, Phi, Gram = window_basis(a, J)
        L = lam_general(c, t, a)
        mZ = kernel_epstein(tau, D) - 2 * prime_sum(L['U'], L['Lam'], tau)
        WZ, _ = form_matrix(mZ, w, wts_w, Phi, tau, wts_t)
        ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, zeros))
        zs = 2 * np.sum(ghat ** 2, axis=1)
        sel = tau > tc
        ghd = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau[sel]))
        rho = np.log(tau[sel] * math.sqrt(abs(D)) / (2 * math.pi)) / math.pi
        tail = 2 * np.sum(ghd ** 2 * rho * wts_t[sel], axis=1)
        for j in range(4):
            P(f'    a={a} j={j}: W[j,j] = {WZ[j,j]:.10e}   2*sum ghat^2 = {zs[j]:.10e}   diff {WZ[j,j]-zs[j]:.2e}   expected missing-tail {tail[j]:.2e}')

# ---------------- V5: Lambda_Q from the log-series (independent of the recursion)
def lam_logseries(c, t, a):
    X = math.exp(2 * a)
    V, r = lattice_values(c, t, X)
    b = r / r[0]; Vp, bp = V[1:], b[1:]
    key = lambda x: int(round(x * 1e7))
    cur = {}
    for v, bb in zip(Vp, bp): cur[key(v)] = [v, bb]
    acc = {}
    k = 1
    while cur:
        for kk, (val, co) in cur.items():
            e = acc.setdefault(kk, [val, 0.0])
            e[1] += (-1) ** (k + 1) / k * co * math.log(val)
        nxt = {}
        for kk, (val, co) in cur.items():
            prod = val * Vp
            ok = prod < X
            for pv, bb in zip(prod[ok], bp[ok]):
                e = nxt.setdefault(key(pv), [pv, 0.0]); e[1] += co * bb
        cur = nxt; k += 1
    # merge dictionary keys that straddle a rounding boundary (gap < 1e-9) by summing
    vals = np.array([v[0] for v in acc.values()]); co = np.array([v[1] for v in acc.values()])
    o = np.argsort(vals); vals, co = vals[o], co[o]
    brk = np.concatenate([[True], np.diff(vals) > 1e-9]); gid = np.cumsum(brk) - 1
    return vals[brk], np.bincount(gid, weights=co), k

P('== V5: Lambda_Q from the recursion vs from the log-series  sum_k (-1)^(k+1)/k [P^k](mu) log mu   (independent route)')
for (c, t, a) in [(1, 0.3, 2.5), (1, 0.05, 2.5), (2, 0.55, 2.5), (1, 0.0, 2.5)]:
    L = lam_general(c, t, a)
    mu, lam, kmax = lam_logseries(c, t, a)
    o = np.argsort(mu); mu, lam = mu[o], lam[o]
    U, Lam = L['U'], L['Lam']
    j = np.minimum(np.searchsorted(U, mu - 1e-6), len(U) - 1)
    found = np.abs(U[j] - mu) < 1e-6
    d = np.abs(Lam[j][found] - lam[found])
    # unmatched weight on either side
    jj = np.minimum(np.searchsorted(mu, U - 1e-6), len(mu) - 1)
    foundU = np.abs(mu[jj] - U) < 1e-6
    P(f'  c={c} t={t} a={a}: |U|={len(U)} series points={len(mu)} (k up to {kmax}); max|Lam_rec - Lam_series| = {d.max():.2e}; '
      f'unmatched series |Lam| max {np.abs(lam[~found]).max() if (~found).any() else 0:.1e}, unmatched U |Lam| max {np.abs(Lam[~foundU]).max() if (~foundU).any() else 0:.1e}')
