"""validate (registered VH1-VH4: compute/receipts/2026-11-03_jitterbug_heegner/proposal.md).
Usage: sage -python validate.py <receipt dir> <out.txt>.  VH1 needs the tier-S files for c = 1, 2 in <receipt dir>/data."""
import sys, os, math, json
import numpy as np
from scipy.special import psi, gamma as sgamma
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'jitterbug'))
from jb_core import *

R = sys.argv[1]
OUT = open(sys.argv[2], 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); OUT.write(s + '\n'); OUT.flush()

def vonmangoldt(N):
    L = np.zeros(N + 1)
    for p in range(2, N + 1):
        if all(p % q for q in range(2, int(p ** .5) + 1)):
            pk = p
            while pk <= N: L[pk] = math.log(p); pk *= p
    return L

def chi(D, n):
    r = 1; m = n; p = 2
    while m > 1:
        if m % p == 0:
            e = 0
            while m % p == 0: m //= p; e += 1
            if p == 2: l = 0 if D % 2 == 0 else (1 if D % 8 == 1 else -1)
            else:
                v = pow(D % p, (p - 1) // 2, p); l = 0 if v == 0 else (1 if v == 1 else -1)
            r *= l ** e
        p += 1
    return r

ok = True
# ---------------- VH1
P('== VH1: regression against 2026-10-30_jitterbug: (c,t)=(1,1) [D=-3] and (2,1) [D=-7], lambda_min both J, |new-old|')
old = 'compute/receipts/2026-10-30_jitterbug/data'
for cnew, cold in ((1.0, 1), (2.0, 2)):
    for a in (1, 1.5, 2, 2.5):
        fn = f'{R}/data/c{cnew:.3f}_a{a:g}.json'
        fo = f'{old}/c{cold}_t1.00_a{a:g}.json'
        if not (os.path.exists(fn) and os.path.exists(fo)):
            P(f'  c={cnew} a={a}: MISSING ({fn} / {fo})'); ok = False; continue
        n = [r['lambda_'][0] for r in json.load(open(fn))['runs']]
        o = [r['lambda_'][0] for r in json.load(open(fo))['runs']]
        dd = max(abs(x - y) for x, y in zip(n, o))
        P(f'  c={cnew:g} a={a:g}: new {n[0]:+.3e}/{n[1]:+.3e}  old {o[0]:+.3e}/{o[1]:+.3e}  max|diff| = {dd:.1e}  {"PASS" if dd <= 1e-9 else "FAIL"}')
        ok &= dd <= 1e-9

# ---------------- VH2
P('== VH2: Lambda_Q (general-value code) vs Lambda(n)(1+chi_D(n)); U integer; b(n) = sum_{d|n} chi_D(d)')
for c, a in ((3, 2.5), (5, 2.5), (11, 2.5), (17, 2.5), (41, 2.5), (41, 3.0)):
    D = 1 - 4 * c
    L = lam_general(c, 1.0, a)
    U, Lam, V, r = L['U'], L['Lam'], L['V'], L['r']
    N = int(math.floor(math.exp(2 * a)))
    if abs(N - math.exp(2 * a)) < 1e-9: N -= 1
    vm = vonmangoldt(N)
    LamA = np.array([0.0] + [vm[n] * (1 + chi(D, n)) for n in range(1, N + 1)])
    LamG = np.zeros(N + 1)
    for u_, l_ in zip(U, Lam): LamG[int(round(u_))] = l_
    isint = np.max(np.abs(U - np.round(U)))
    bA = np.array([0.0] + [sum(chi(D, d) for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)])
    b = np.zeros(N + 1)
    for v, rr in zip(V, r):
        if abs(v - round(v)) < 1e-9 and 1 <= round(v) <= N: b[int(round(v))] = rr / r[0]
    e1 = np.max(np.abs(LamG - LamA)); e2 = np.max(np.abs(b[1:] - bA[1:]))
    good = (e1 < 1e-9) and (e2 < 1e-9) and isint < 1e-9
    ok &= good
    P(f'  c={c} D={D} a={a:g} |U|={len(U)} max|U-int|={isint:.1e} max|Lam-Lam(1+chi)|={e1:.2e} max|b-sum chi|={e2:.1e} r_min={int(L["rmin"])}  {"PASS" if good else "FAIL"}')

# ---------------- VH3
P('== VH3: k_Z = k_zeta + k_L(chi_D) (odd character), tau in [0,300]')
tau = np.linspace(0, 300, 6001)
for c in (3, 5, 11, 17, 41):
    D = 1 - 4 * c; q = -D
    kz = kernel_epstein(tau, D)
    kk = psi(0.25 + 0.5j * tau).real - math.log(math.pi) + math.log(q / math.pi) + psi(0.75 + 0.5j * tau).real
    e = np.max(np.abs(kz - kk)); ok &= e < 1e-12
    P(f'  c={c} D={D}: max|k_Z - k_zeta - k_L| = {e:.1e}  {"PASS" if e < 1e-12 else "FAIL"}')

# ---------------- VH4
def theta(c, t, y, N=24):
    m, n = np.meshgrid(np.arange(-N, N + 1), np.arange(-N, N + 1), indexing='ij')
    Q = m * m + t * m * n + c * n * n
    sq = math.sqrt(abs(disc(c, t)))
    return np.exp(-2 * math.pi * np.multiply.outer(y, Q) / sq).sum(axis=(-1, -2))
def Lam_theta_s(c, t, s, nq=600, Umax=math.log(30)):
    x, wq = np.polynomial.legendre.leggauss(nq)
    u = (x + 1) / 2 * Umax; wu = wq / 2 * Umax; y = np.exp(u)
    return np.sum(wu * (theta(c, t, y) - 1) * (y ** s + y ** (1 - s))) + 1 / (s - 1) - 1 / s
P('== VH4: theta side at c = 11 (D=-43) and generic c = 3.7 (D=-13.8)')
for c in (11.0, 3.7):
    t = 1.0; D = disc(c, t); Aa = math.sqrt(abs(D)) / (2 * math.pi); y0 = 0.7
    f1 = float(theta(c, t, np.array(1 / y0), N=80) / (y0 * theta(c, t, np.array(y0), N=80)) - 1)
    s = 2 + 3j; Xc = 6.0e4
    V, r = lattice_values(c, t, Xc)
    Zs = np.sum(r * V ** (-s)) + (2 * math.pi / math.sqrt(abs(D))) * Xc ** (1 - s) / (s - 1)
    lhs = Aa ** s * complex(sgamma(s)) * Zs; rhs = Lam_theta_s(c, t, s)
    rel = abs(lhs - rhs) / abs(rhs)
    s2 = 0.3 + 1.7j; fe = abs(Lam_theta_s(c, t, s2) - Lam_theta_s(c, t, 1 - s2))
    good = abs(f1) < 1e-12 and rel < 1e-8 and fe < 1e-12; ok &= good
    P(f'  c={c}: Theta(1/y)=y Theta(y): {f1:.1e}; A^s Gamma Z_direct = {lhs:.10f}, theta-integral = {rhs:.10f}, rel diff {rel:.1e}; |Lambda(s)-Lambda(1-s)| = {fe:.1e}  {"PASS" if good else "FAIL"}')

P('== OVERALL', 'PASS' if ok else 'FAIL')
