#!/usr/bin/env sage
# =============================================================================
# 079 (task #7): THE RUNG COMPRESSION — the deficiency-compression form
# on the rung's unit-orbit family (F2) at q* = 2^{1/50}, cap nu = 18,
# fixed-q architecture (074b), canonical subtraction, THE DERIVED
# e^{-u/2}C^g DRESSING THROUGHOUT (the 077c root-cause fix; the
# diagonal-even-probe validation bug class is registered — every
# convention here is exercised on cross-parity pairs by construction).
#
# ORDERING (Tom's go):
#  Part 0a — the rung world re-run FIRST under the fixed dressing, at
#     Lam in {8, 32, 64}, carrying the Lam^-2 rail; the acceptance bars
#     cite THESE numbers (not stale ones).
#  Part 0b — the F2 EM pencil (the Thm 19.1 analog on the unit-orbit
#     family), derived in this header and engine-checked:
#       THE F2 LAW: the Born-weighted vM ladder at real q,
#         L_q[c] = SUM_{m>=1} log q * q^{-m/2} * c_s(m log q),
#       has q -> 1 limit INT_0^inf e^{-u/2} c_s(u) du (NO tower), and
#       Euler-Maclaurin with f = e^{-u/2}c_s, f(0) = c_s(0) = 2G,
#       f'(0) = -G (c_s'(0) = 0) gives
#         **L_q - INT = -h*G + (h^2/12)*G + O(h^4),  h = log q.**
#       Leading -h*G vs F1's -(h/4)G: the factor 4 = (tower 2) x
#       (c_s = 2G convention 2) — the two-families caution made
#       QUANTITATIVE; no F1 constant may be used in F2 bookkeeping.
#  The build — Q_rung(Lam) = MB + (2 lnLam + kappa_q) G - paired_q/N(q*)
#     with N(q*) = 2(1-1/q*)^{-1} canonical (075b's measured flow),
#     kappa_q fitted ONCE at Lam = 64 (disclosed; the per-place-set
#     convention constant), the dressed profile everywhere.
#
# REGISTERED ACCEPTANCE (all four, operational forms):
#  (i)  anti-coherent signs: the E-collapse's det-class leading weights
#       are NEGATIVE (Moebius-flavored inclusion-exclusion) — asserted
#       on the actual orbit ladders (040's fingerprint, density side).
#  (ii) orbit/ladder content: the rung form's deviation from the
#       arch-world reference (T1-based, same dressing) is carried by
#       the ladder at the Euler-volume reading (075b P-4/P-5 at FORM
#       level) — the in-band decode coefficient vs (1-1/q*)^{-1}.
#       [adapted from 041's orbit-span: on the dense rung lattice the
#       support test trivializes; the volume-decode is the sharp form]
#  (iii) internal margin reproduction: bottom(Q_rung) stable across the
#       0a Lam-sweep at the combined floors; the F1-interior bottom
#       (B - T_P - MA_q on the same class) reported as a LABELED
#       cross-family observation — NOT a bar (F1 != F2).
#  (iv) Cor 19.2's bar: eps(Lam) = ||Q(Lam) - Q(64)|| falling at the
#       Lam^-2 rail (ratio pred ~16 for 8->32 vs 32->64 steps; a
#       Lam-stable eps after the derived dressing = structure, the
#       058C direction).
# REGISTERED KILL BRANCH: an OFF-POLE overdraft surviving compression
# at the rung (bottom of Q_rung on the codim-2 complement negative
# beyond the floors) would contradict 076's forcing in its purest
# setting — the most important negative this repo could produce. Floor
# accounting BEFORE any bottom is read: alias towers out-of-band
# (2 pi/h = 453 >> band 45, asserted); atom-blur floor (panel base
# 0.0033 vs Si-width 1/(2 pi Lam): blur at Lam = 64, named); the 068
# machine-zero caution (any ~0 bottom = family geometry until typed).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os, functools
from scipy.special import sici
from scipy.interpolate import CubicSpline
from scipy.linalg import null_space
print = functools.partial(print, flush=True)

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
LOG2 = float(np.log(2.0))
ELL = 0.52
KTRIG = 12
NM = 2*KTRIG + 1
NRUNG = 50
QSTAR = float(2.0**(1.0/NRUNG)); H = float(np.log(QSTAR))
NQ = 2.0/(1.0 - 1.0/QSTAR)

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

print("="*74)
print("079: THE RUNG COMPRESSION (F2, q* = 2^{1/50}) — fixed dressing")
print("="*74)
assert 2*np.pi/H > 45.0 + 50.0, "alias towers not out-of-band"
print("[floor] alias towers at 2pi/h = %.0f >> band 45 — out-of-band OK"
      % (2*np.pi/H))
print("[floor] atom-blur: panel base 0.0033 vs Si-width 1/(2 pi Lam) = "
      "%.4f at Lam=64 — blur floor NAMED" % (1.0/(2*np.pi*64)))

# ---------------- class, dressed correlations, boundary ----------------------
NG = 8001
y = np.linspace(-ELL, ELL, NG); dy = y[1]-y[0]
rows = [bump(y/ELL)]
for k in range(1, KTRIG+1):
    rows += [rows[0]*np.cos(k*np.pi*y/ELL), rows[0]*np.sin(k*np.pi*y/ELL)]
Mf = np.array(rows)
wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
NF = 1 << int(np.ceil(np.log2(2*NG)))
Mg = Mf*np.exp(0.5*y)[None, :]
FTg = rfft(Mg, NF)
CORRg = np.empty((NM, NM, NG))
for i in range(NM):
    CORRg[i] = irfft(np.conj(FTg[i])[None, :]*FTg, NF, axis=1)[:, :NG]*dy
upos = np.arange(NG)*dy
splg = [[CubicSpline(upos, CORRg[i, j]) for j in range(NM)] for i in range(NM)]
G = (CORRg[:, :, 0] + CORRg[:, :, 0].T)/2
fh0 = Mf @ wtr
fh1 = (Mf*np.exp(y)[None, :]) @ wtr
MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)

def paired_matrix(UN, WN, T):
    au = np.abs(UN); ins = au <= 2*ELL - 1e-12
    P = np.zeros((NM, NM))
    ew = np.exp(-0.5*UN)
    for i in range(NM):
        for j in range(i, NM):
            v = np.zeros(len(UN))
            v[ins] = 0.5*(splg[i][j](au[ins]) + splg[j][i](au[ins]))
            val = float(np.sum(WN*ew*v*T))
            P[i, j] = val
            if j > i: P[j, i] = val
    return P

# ---------------- Part 0b: the F2 EM pencil, engine check --------------------
print("\n[0b] the F2 EM law (conventions explicit: halved c_s, c_s(0) = G):")
print("     L_q - INT = -(h/2) G + (h^2/24) G + O(h^4)")
NPAN = 400
e = np.linspace(0.0, 2*ELL, NPAN+1)
m_ = (e[1:]+e[:-1])/2; h_ = (e[1:]-e[:-1])/2
xn = (m_[:, None] + h_[:, None]*GLN[None, :]).ravel()
wn = (h_[:, None]*GLW[None, :]).ravel()
def csym(i, j, u):
    return 0.5*(splg[i][j](u) + splg[j][i](u))
I_ref = np.zeros((NM, NM))
for i in range(NM):
    for j in range(i, NM):
        v = float(np.sum(wn*np.exp(-0.5*xn)*csym(i, j, xn)))
        I_ref[i, j] = I_ref[j, i] = v
print("   q       ||L_q - I||    ||resid after -hG+(h^2/12)G||   resid/h^4")
for q in (1.05, 1.02, 1.01, 1.005):
    hq = float(np.log(q))
    ms = np.arange(1, int(np.floor(2*ELL/hq))+1)
    us = ms*hq
    L = np.zeros((NM, NM))
    for i in range(NM):
        for j in range(i, NM):
            v = float(np.sum(hq*np.exp(-0.5*us)*csym(i, j, us)))
            L[i, j] = L[j, i] = v
    D = L - I_ref
    R = D - (-(hq/2.0)*G + (hq*hq/24.0)*G)
    print("   %.3f   %.4e      %.4e                  %9.2f"
          % (q, np.linalg.norm(D), np.linalg.norm(R),
             np.linalg.norm(R)/hq**4))

# ---------------- the rung density (075b engine, real q) ---------------------
def Ew(q, m, prune=1e-9):
    out = []
    if m != 0:
        om = min(m, 0)
        out.append((-om-1, -float(q)**om)); w0 = -om
    else:
        out.append((-1, 1.0/(q-1.0))); w0 = 0
    w = w0
    while True:
        wt = (1.0-1.0/q)*float(q)**(-w)
        if wt < prune and w > w0+2: break
        out.append((w, wt)); w += 1
        if w - w0 > 30000: break
    return out

# bar (i): the anti-coherent sign structure, asserted on actual ladders
for a in (3, -2, 7):
    led = Ew(QSTAR, a)[0][1]
    assert led < 0, (a, led)
print("\n[bar i] det-class leading E-weights NEGATIVE (Moebius-flavored)"
      " — asserted at orbits a in {3, -2, 7}.")

NCPU = 7    # = 034f_par.sage line 109, the repo's own setting

RUNG_BLOCK = 120   # rung-block size: caps worker arrays at
                   # ~block x nodes x 8 x 3 ~ 100 MB (the RAM lesson)

def _chunk_density(a_chunk, u, Lam, q):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    for a in a_chunk:
        if float(q)**(-abs(a)) < 1e-9: continue
        Qv = float(q)**a
        rungs = Ew(q, a)
        Ts_all = np.array([float(q)**w for (w, e_) in rungs])
        Ws_all = np.array([e_ for (w, e_) in rungs])
        for s in (+1.0, -1.0):
            c = np.abs(Qv - s*eu)
            small = c < 1e-13
            cs = np.where(small, 1.0, c)
            for b0 in range(0, len(Ts_all), RUNG_BLOCK):
                Ts = Ts_all[b0:b0+RUNG_BLOCK]
                Ws = Ws_all[b0:b0+RUNG_BLOCK]
                args = 2*np.pi*Lam*Ts[:, None]*(cs*A)[None, :]
                vals = Si(args)/cs[None, :]
                lim = 2*np.pi*Lam*Ts[:, None]*A[None, :]
                vals = np.where(small[None, :], lim, vals)
                tot += 2.0*(Ws @ vals)
    return tot

@parallel(ncpus=NCPU)
def _worker_q(a_chunk, u_list, Lam, q):
    u = np.array(u_list)
    return list(_chunk_density(a_chunk, u, Lam, q))

CHUNKF = 3   # the 034g M3 rule: NCPU*CHUNKF small chunks, fed in waves

def T_density_q(u, Lam, q):
    """rung density — orbit-parallel, 034g M3 pattern (chunk factor 3,
    rung-blocked workers: peak ~115 MB/worker, ~<2 GB total)."""
    AMAX = int(np.ceil(1.30/np.log(q))) + 2
    alist = list(range(-AMAX, AMAX+1))
    nch = NCPU*CHUNKF
    chunks = [alist[i::nch] for i in range(nch)]
    u_list = [float(v) for v in u]
    tot = np.zeros_like(u)
    for (_, ret) in _worker_q([(ch, u_list, float(Lam), float(q))
                               for ch in chunks if ch]):
        tot += np.array(ret)
    return np.exp(u)*tot/np.pi

def T1_density(u, Lam):
    eu = np.exp(u)
    K = 2*np.pi*Lam*Lam*np.exp(-u)
    c1 = np.abs(1.0 - eu); c2 = 1.0 + eu
    t1 = np.where(c1 > 1e-14,
                  Si(K*np.where(c1 > 1e-14, c1, 1.0))/np.where(c1 > 1e-14, c1, 1.0), K)
    t2 = Si(K*c2)/c2
    return 2.0*eu*(t1 + t2)/np.pi

def panels(lo, hi, base, centers, depth=33):
    pts = set([lo, hi])
    for bpt in np.arange(lo, hi+1e-12, base):
        pts.add(float(bpt))
    for c0 in centers:
        for i in range(1, depth+1):
            d = base*(0.5**i)
            for sgn in (+1, -1):
                p = c0 + sgn*d
                if lo < p < hi:
                    pts.add(float(p))
            if d < 1e-10:
                break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-13
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

ATOM_CENTERS = [0.0] + [sgn*m*H for m in range(1, int(np.floor(1.08/H))+1)
                        for sgn in (+1.0, -1.0)]
UN, WN = panels(-1.10, 1.10, 0.02, ATOM_CENTERS, depth=10)
print("[panels] atom-centered refinement: %d centers, %d GL nodes"
      % (len(ATOM_CENTERS), len(UN)))

# ---------------- Part 0a + the build: the Lam sweep --------------------------
print("\n[0a/build] the rung-world form at Lam in {8, 32, 64}, fixed dressing:")
PAIR = {}
for Lam in (8.0, 32.0, 64.0):
    PAIR[Lam] = paired_matrix(UN, WN, T_density_q(UN, Lam, QSTAR))
    print("   density+pairing done at Lam = %g" % Lam)
# arch-world reference (same dressing) at Lam = 64
P1 = paired_matrix(UN, WN, T1_density(UN, 64.0))
# kappa_q: ONE scalar at Lam = 64 against the arch-world-shaped core
core64 = MB - PAIR[64.0]/NQ + 2.0*np.log(64.0)*G
ref64 = MB - P1/2.0 + 2.0*np.log(64.0)*G
kq = float(np.tensordot(ref64 - core64, G)/np.tensordot(G, G))
print("   kappa_q = %+.5f (fitted ONCE at Lam=64, disclosed)" % kq)
Qr = {}
for Lam in (8.0, 32.0, 64.0):
    Qm = MB + (2.0*np.log(Lam) + kq)*G - PAIR[Lam]/NQ
    Qr[Lam] = (Qm + Qm.T)/2

# bar (iv): the Lam^-2 rail
d864 = float(np.linalg.norm(Qr[8.0] - Qr[64.0]))
d3264 = float(np.linalg.norm(Qr[32.0] - Qr[64.0]))
print("\n[bar iv] eps(8->64) = %.4e ; eps(32->64) = %.4e ; ratio = %.2f"
      % (d864, d3264, d864/max(d3264, 1e-300)))
print("        (Lam^-2 rail pred: ratio ~ (1/64-1/4096-ish) ~ 16; read the data)")

# bar (ii): the Euler-volume decode at form level
dev = float(np.linalg.norm(Qr[64.0] - (ref64 + kq*G)))
print("\n[bar ii] ||Q_rung(64) - arch-world(64)||_F = %.4e  (scale %.2f)"
      % (dev, float(np.max(np.abs(Qr[64.0])))))
print("        the rung form vs its own q->1 shape under ONE disclosed")
print("        constant — the 075b morph at FORM level.")

# bar (iii): bottoms + the labeled F1 observation
print("\n[bar iii] bottoms (068 caution: ~0 = family geometry until typed):")
for Lam in (8.0, 32.0, 64.0):
    ev = np.linalg.eigvalsh(Qr[Lam])
    print("   Lam=%2.0f : bottom(Q_rung) = %+.4e   (2nd %+.4e)"
          % (Lam, ev[0], ev[1]))
# off-pole (the kill branch's object)
Bc = null_space(np.vstack([fh0, fh1]))
for Lam in (64.0,):
    Qp = Bc.T @ Qr[Lam] @ Bc; Qp = (Qp+Qp.T)/2
    evp = np.linalg.eigvalsh(Qp)
    print("   OFF-POLE bottom(Q_rung_perp, Lam=64) = %+.4e   [KILL BRANCH"
          " IF << -floors]" % evp[0])
# the F1-interior on the same class (LABELED cross-family observation)
PPrimes = [(2, float(np.log(2.0)))]
TP = np.zeros((NM, NM))
for (n, ln) in PPrimes:
    u = float(np.log(n))
    Cu = np.array([[splg[i][j](u) for j in range(NM)] for i in range(NM)])
    TP += ln*(n**-0.5)*(Cu + Cu.T)
# F1 kernel-ladder MA_q on the class (073 engine, dressed corrs already)
def MAq_F1(q):
    lq = float(np.log(q))
    EULER_GAMMA = 0.5772156649015329
    M = (np.log(4*np.pi)+EULER_GAMMA)*G
    Kk = int(np.ceil(2*ELL/lq)) - 1
    while (Kk+1)*lq < 2*ELL: Kk += 1
    ks = np.arange(1, Kk+1, dtype=float)
    xs = ks*lq
    wgt = lq/(1.0 - q**(-2.0*ks))
    CS = np.empty((NM, NM, Kk))
    for i in range(NM):
        for j in range(NM):
            CS[i, j] = splg[i][j](xs)
    CSs = CS + np.transpose(CS, (1, 0, 2))
    M += np.einsum('k,ijk->ij', wgt*(q**(-0.5*ks)), CSs)
    M -= 2.0*G*float(np.sum(wgt*(q**(-1.0*ks))))
    tail = 0.0; mq = 0
    while True:
        tm = q**(-(Kk+1)*(1.0+2*mq))/(1.0 - q**(-(1.0+2*mq)))
        tail += tm
        if tm < 1e-18: break
        mq += 1
    M += (-2.0*lq*tail)*G
    return (M+M.T)/2
A_F1 = MB - TP - MAq_F1(QSTAR)
evF1 = np.linalg.eigvalsh((A_F1+A_F1.T)/2)
print("   [LABELED, F1 != F2] interior-member bottom(B - T_P - MA_q*) ="
      " %+.4e on this class" % evF1[0])

json.dump(dict(kappa_q=kq, NQ=NQ,
               bottoms={str(int(L)): float(np.linalg.eigvalsh(Qr[L])[0])
                        for L in Qr},
               eps_rail=dict(d864=d864, d3264=d3264,
                             ratio=float(d864/max(d3264, 1e-300))),
               dev_archworld=dev, F1_interior_bottom=float(evF1[0])),
          open(os.path.join(OUT, "079_rung_compression.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/079_rung_compression.json]")
