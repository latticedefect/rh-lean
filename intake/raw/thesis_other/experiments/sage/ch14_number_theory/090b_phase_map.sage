#!/usr/bin/env sage
# =============================================================================
# 090b: THE LAMBDA-MAP OF THE SPECTRAL PHASE BOUNDARY — per lambda: is
# the bottom gap N-STABLE (discrete eigenvalue) or c/N-COLLAPSING
# (continuum edge)? 020's "onset in lambda^2 in (4,13)" re-read as the
# phase boundary; 090 found the edge at lambda^2 = 13 (c ~ 80, six
# steps). Registered: per lambda^2 in {2, 4, 6, 8, 10}: the N-ladder
# {16, 20, 24, 28, 32, 36} at dps 100 (one cached build per lambda,
# sub-blocks); the read: increments of |log10 gap| per dN=4 — STEADY
# c/N = edge; SHRINKING-to-zero increments (gap flat in N) = discrete.
# The boundary = where the behavior switches. Logs to _out (the /tmp
# lesson). Identification-flag carried: is the onset tied to the
# window reaching gamma_1?
# =============================================================================
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr)
import json, os, functools
print = functools.partial(print, flush=True)

OUT = os.path.join(os.path.dirname(__file__), "_out")
print("="*74)
print("090b: THE PHASE-BOUNDARY LAMBDA-MAP")
print("="*74)

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)

def build_QW(lam_sq, N):
    """CCM QW at framework lambda (= 019's build, verbatim conventions)."""
    N = int(N)
    lam = sqrt(mpf(lam_sq)); L = 2*log(lam); PI = pi
    idx = list(range(-N, N+1)); dim = int(len(idx))
    def W02(n, m):
        n = mpf(n); m = mpf(m)
        num = 32*L*sinh(L/4)**2*(L**2 - 16*PI**2*n*m)
        den = (L**2 + 16*PI**2*n**2)*(L**2 + 16*PI**2*m**2)
        return num/den
    def qnm(n, m, y):
        if n == m:
            return 2*(L - y)*cos(2*PI*n*y/L)/L
        return (sin(2*PI*m*y/L) - sin(2*PI*n*y/L))/(PI*(n - m))
    def Wp(n, m):
        s = mpf(0)
        for p in [pp for pp in PRIMES if pp <= lam_sq]:
            lp = log(mpf(p)); k = 1
            while True:
                y = k*lp
                if y > L: break
                s += lp*mpf(p**k)**(mpf(-1)/2)*qnm(n, m, y); k += 1
        return s
    rho = lambda x: exp(x/2)/(exp(x) - exp(-x))
    eL2 = exp(L/2)
    cw = (mpf(1)/2*log((eL2-1)/(eL2+1)) + atan(eL2) - PI/4 + euler/2
          + mpf(1)/2*log(8*PI))
    aL = {}; bL = {}; gL = {}
    for n in range(0, N+1):
        aL[n] = quad(lambda x: sin(2*PI*n*x/L)*rho(x), [0, L])/PI
        bL[n] = quad(lambda x: x*cos(2*PI*n*x/L)*rho(x), [0, L])/L
        gL[n] = quad(lambda x: (cos(2*PI*n*x/L) - exp(-x/2))*rho(x), [0, L]) + cw
    A = lambda n: (aL[n] if n >= 0 else -aL[-n])
    Bb = lambda n: bL[abs(n)]
    G = lambda n: gL[abs(n)]
    def WR(n, m):
        if n == m: return 2*G(n) - 2*Bb(n)
        return (A(m) - A(n))/(n - m)
    QW = mpmatrix(dim, dim)
    for i, n in enumerate(idx):
        for j, m in enumerate(idx):
            QW[i, j] = W02(n, m) - Wp(n, m) - WR(n, m)
    for i in range(dim):
        for j in range(i+1, dim):
            v = (QW[i, j] + QW[j, i])/2
            QW[i, j] = v; QW[j, i] = v
    return QW

def sub_block(QW, Nbig, N):
    """central (2N+1) block of the (2Nbig+1) matrix."""
    off = int(Nbig - N); d = int(2*N + 1)
    M = mpmatrix(d, d)
    for i in range(d):
        for j in range(d):
            M[i, j] = QW[off+i, off+j]
    return M

def parity_blocks(QW, N):
    N = int(N); dim = int(2*N + 1); r2 = mpf(1)/sqrt(mpf(2))
    Cp = mpmatrix(dim, int(N+1)); Cp[N, 0] = mpf(1)
    for k in range(1, N+1):
        Cp[N+k, k] = r2; Cp[N-k, k] = r2
    Cm = mpmatrix(dim, N)
    for k in range(1, N+1):
        Cm[N+k, k-1] = r2; Cm[N-k, k-1] = -r2
    return Cp.T*QW*Cp, Cm.T*QW*Cm

def sector_eigs(B):
    return sorted(eigsy(B, eigvals_only=True))

def lanczos_betas(B, v0=None):
    """full-reorthogonalized Lanczos on the sector block; returns betas."""
    n = int(B.rows)
    if v0 is None:
        v0 = mpmatrix(n, int(1)); v0[0, 0] = mpf(1)
    nrm = sqrt(sum(v0[i, 0]**2 for i in range(n)))
    q = [v0/nrm]
    alphas = []; betas = []
    for k in range(n-1):
        w = B*q[k]
        a = sum(w[i, 0]*q[k][i, 0] for i in range(n))
        alphas.append(a)
        w = w - a*q[k] - (betas[-1]*q[k-1] if k > 0 else 0)
        for qq in q:                       # full reorthogonalization x2
            c = sum(w[i, 0]*qq[i, 0] for i in range(n)); w = w - c*qq
        for qq in q:
            c = sum(w[i, 0]*qq[i, 0] for i in range(n)); w = w - c*qq
        b = sqrt(sum(w[i, 0]**2 for i in range(n)))
        betas.append(b)
        if b < mpf(10)**(-(mp.dps - 10)):
            break
        q.append(w/b)
    return betas


mp.dps = 100
RESB = {}
for lam2 in (2, 4, 6, 8, 10):
    lam2 = int(lam2)
    CACHE = os.path.join(OUT, "090b_QW_l%d_N36_dps100.json" % lam2)
    if os.path.exists(CACHE):
        rows = json.load(open(CACHE))
        d = len(rows)
        QWB = mpmatrix(int(d), int(d))
        for i in range(d):
            for j in range(d):
                QWB[i, j] = mpf(rows[i][j])
        print("\n[lam^2 = %d] build loaded from cache." % lam2)
    else:
        QWB = build_QW(lam2, 36)
        d = QWB.rows
        json.dump([[nstr(QWB[i, j], 105) for j in range(d)] for i in range(d)],
                  open(CACHE, "w"))
        print("\n[lam^2 = %d] build done + cached." % lam2)
    lads = {}
    glog = []
    for N in (16, 20, 24, 28, 32, 36):
        N = int(N)
        B = sub_block(QWB, 36, N)
        Bp, Bm = parity_blocks(B, N)
        ep = sector_eigs(Bp); em = sector_eigs(Bm)
        gap = em[0] - ep[0]
        lads[N] = dict(minp=float(ep[0]), gap=float(gap),
                       win_p=float(ep[1]-ep[0]), win_m=float(em[1]-em[0]),
                       sgn=int(1 if gap > 0 else -1))
        lg = float(log(abs(gap))/log(10)) if gap != 0 else None
        lads[N]["log10gap"] = lg
        glog.append(lg)
        print("   N=%2d : gap = %s (sign %+d)  win: %.3e / %.3e"
              % (N, nstr(gap, 6), lads[N]["sgn"],
                 lads[N]["win_p"], lads[N]["win_m"]))
    inc = [abs(glog[i+1]-glog[i]) for i in range(len(glog)-1)]
    Nm = [18, 22, 26, 30, 34]
    cv = [inc[i]*Nm[i] for i in range(5)]
    verdict = ("EDGE (c/N steady)" if min(cv) > 20 and max(cv)/max(min(cv),1e-9) < 3
               else ("DISCRETE (gap N-stable)" if max(inc) < 0.5 else "MIXED/read"))
    print("   |dlog10 gap| per dN=4: %s ; c = incr*N: %s -> %s"
          % (["%.2f" % v for v in inc], ["%.0f" % v for v in cv], verdict))
    RESB[lam2] = dict(ladder=lads, increments=inc, cN=cv, verdict=verdict)

json.dump(RESB, open(os.path.join(OUT, "090b_phase_map.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/090b_phase_map.json]")
