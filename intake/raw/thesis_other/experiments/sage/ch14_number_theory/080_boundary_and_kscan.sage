#!/usr/bin/env sage
# =============================================================================
# 080: PART 0 BEFORE THE WARD SWEEP — (0a) the rung world's OWN boundary
# (the labeled O(0.3) pole artifact derived and removed, data-led), and
# (0b) the K-SCAN CONTROL on the three-station few-e-5 coincidence (the
# 032c discipline: if the three bottoms co-move under class enrichment,
# the shared scale is evaluation geometry, not structure — registered
# as a CONTROL, not a question).
#
# 0a REGISTERED LOGIC (from 079's own data): the full-class deficit of
#   the rung-world form has bottom −0.33 with 2nd eigenvalue −0.019 —
#   ESSENTIALLY RANK-1 IN THE POLE PLANE — and is Λ-STABLE
#   (−0.338/−0.335/−0.325), which discriminates BOUNDARY-like (Λ-flat)
#   from COUNTERTERM-like (lnΛ-linear). Steps: (i) identify the bottom
#   direction's pole coordinates (fh0 vs fh1); (ii) the derived
#   candidate: ONE missing pole charge x·|d⟩⟨d| (e.g. the world's s = 1
#   content shared between arch factor and ladder); (iii) add it,
#   re-read the bottom; (iv) decode x against clean constants and check
#   Λ-flatness across the saved Q(8/32/64) deficits. Branches: clean
#   constant + Λ-flat = the rung world's own MB derived; x drifting
#   with lnΛ = a counterterm share (different fix); messy = report and
#   stop (ask, don't model).
# 0b REGISTERED CONTROL: KTRIG ∈ {8, 12, 16}; the three stations'
#   domain bottoms per class. Co-movement (common scaling with class
#   size/grading) ⟹ the few-e-5 is family evaluation geometry — the
#   in-cone statements remain construction-grade shape confirmations
#   on their domains (032c standing); independent behavior would be
#   the surprise to report.
# M3 rules: NCPU = 7, CHUNKF = 3 waves, RUNG_BLOCK = 120, flushed
# prints; ONE rung-density build per Λ (class-independent nodes),
# reused across the K-scan.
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
NRUNG = 50
QSTAR = float(2.0**(1.0/NRUNG)); H = float(np.log(QSTAR))
NQ = 2.0/(1.0 - 1.0/QSTAR)
KAPPA2 = 0.0218        # the {inf,2} world's locked constant
NCPU = 7
CHUNKF = 3
RUNG_BLOCK = 120

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

print("="*74)
print("080: the rung-world boundary (0a) + the K-scan control (0b)")
print("="*74)

# ---------------- class builder (parametrized by KTRIG) ----------------------
def build_class(KT):
    NM = 2*KT + 1
    NG = 8001
    y = np.linspace(-ELL, ELL, NG); dy = y[1]-y[0]
    rows = [bump(y/ELL)]
    for k in range(1, KT+1):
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
    return dict(KT=KT, NM=NM, y=y, dy=dy, Mf=Mf, wtr=wtr, splg=splg,
                G=G, fh0=fh0, fh1=fh1, MB=MB)

def paired_matrix(cls, UN, WN, T):
    NM = cls["NM"]; splg = cls["splg"]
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

# ---------------- densities (built ONCE; class-independent) -------------------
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

def T_density_q(u, Lam, q):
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

JCAP = 34; WCAP = 44
def ladder_xint(c, A, Lam, omega):
    small = c < 1e-13
    cs = np.where(small, 1.0, c)
    out = np.zeros_like(c)
    for w in range(-omega, WCAP+1):
        arg = 2*np.pi*Lam*(2.0**w)*cs*A
        out += (2.0**(-w-1))*np.where(small, 2*np.pi*Lam*(2.0**w)*A, Si(arg)/cs)
    argm = 2*np.pi*Lam*(2.0**(-omega-1))*cs*A
    out -= (2.0**omega)*np.where(small, 2*np.pi*Lam*(2.0**(-omega-1))*A, Si(argm)/cs)
    out += np.where(small, 0.0, (np.pi/2)*(2.0**(-WCAP-1))/cs)
    return out/np.pi

def T2_density(u, Lam, KMAX=14):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    for k in range(-KMAX, KMAX+1):
        for s in (+1.0, -1.0):
            c = np.abs((2.0**k) - s*eu)
            if k != 0:
                om = 0 if k > 0 else k
                tot += 2.0*ladder_xint(c, A, Lam, om)
            else:
                for j in range(1, JCAP+1):
                    tot += 2.0*(2.0**(-j))*ladder_xint(c, A, Lam, j)
    return eu*tot

ATOM_CENTERS = [0.0] + [sgn*m*H for m in range(1, int(np.floor(1.08/H))+1)
                        for sgn in (+1.0, -1.0)]
UNq, WNq = panels(-1.10, 1.10, 0.02, ATOM_CENTERS, depth=10)
UN2, WN2 = panels(-1.10, 1.10, 0.02, [0.0, LOG2, -LOG2])
print("[densities] building (7-core waves; one per world/Lam)...")
Tq = {L: T_density_q(UNq, L, QSTAR) for L in (8.0, 32.0, 64.0)}
print("   rung densities done (Lam = 8, 32, 64)")
T2 = {32.0: T2_density(UN2, 32.0)}
print("   {inf,2} density done (Lam = 32)")

def MAq_F1(cls, q):
    lq = float(np.log(q))
    EULER_GAMMA = 0.5772156649015329
    NM = cls["NM"]; splg = cls["splg"]; G = cls["G"]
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

def forms_for(cls, kq):
    """the three stations' matrices on class cls."""
    MB, G = cls["MB"], cls["G"]
    out = {}
    # F2 rung world at Lam=64 (+ deficits at 8/32 for 0a's Lam-test)
    out["Qr"] = {}
    for L in (8.0, 32.0, 64.0):
        P = paired_matrix(cls, UNq, WNq, Tq[L])
        Qm = MB + (2.0*np.log(L) + kq)*G - P/NQ
        out["Qr"][L] = (Qm + Qm.T)/2
    # S={inf,2} world at Lam=32
    P2 = paired_matrix(cls, UN2, WN2, T2[32.0])
    Q2 = MB + (2.0*np.log(32.0) + KAPPA2)*G - P2/4.0
    out["Q2"] = (Q2 + Q2.T)/2
    # F1 interior member
    u = LOG2
    NM = cls["NM"]; splg = cls["splg"]
    Cu = np.array([[splg[i][j](u) for j in range(NM)] for i in range(NM)])
    TP = LOG2*(2.0**-0.5)*(Cu + Cu.T)
    AF1 = MB - TP - MAq_F1(cls, QSTAR)
    out["AF1"] = (AF1 + AF1.T)/2
    return out

# ---------------- Part 0a: the rung world's boundary (data-led) ---------------
print("\n[0a] the rung-world boundary — data-led derivation:")
cls12 = build_class(12)
KQ79 = 0.08163   # 079's disclosed kappa_q (Lam=64 fit) — reused, no refit
F12 = forms_for(cls12, KQ79)
fh0, fh1 = cls12["fh0"], cls12["fh1"]
n0 = fh0/np.linalg.norm(fh0); n1v = fh1 - (fh1 @ n0)*n0
n1 = n1v/np.linalg.norm(n1v)          # orthonormal pole basis (n0, n1)
print("   Lam | bottom     2nd       |<v,n0>|  |<v,n1>|   (the deficit's anatomy)")
XS = {}
for L in (8.0, 32.0, 64.0):
    ev, vec = np.linalg.eigh(F12["Qr"][L])
    v = vec[:, 0]
    XS[L] = dict(bot=float(ev[0]), b2=float(ev[1]),
                 c0=float(abs(v @ n0)), c1=float(abs(v @ n1)), v=v)
    print("   %3.0f | %+0.4f   %+0.4f    %.3f     %.3f"
          % (L, ev[0], ev[1], abs(v @ n0), abs(v @ n1)))
# the derived candidate: one missing pole charge along the measured direction
v64 = XS[64.0]["v"]
d = (v64 @ n0)*n0 + (v64 @ n1)*n1
d = d/np.linalg.norm(d)               # the deficit's pole direction
x = {L: -float(XS[L]["v"] @ F12["Qr"][L] @ XS[L]["v"]) for L in (8.0, 32.0, 64.0)}
print("   charge fit x(Lam) = -<v,Qv>: %.4f / %.4f / %.4f  (Lam-FLAT = boundary)"
      % (x[8.0], x[32.0], x[64.0]))
Qfix = F12["Qr"][64.0] + x[64.0]*np.outer(d, d)
evf = np.linalg.eigvalsh((Qfix+Qfix.T)/2)
print("   with the single-charge correction x*|d><d| at Lam=64:")
print("   bottom: %+0.4f -> %+0.4f   (2nd %+0.4f)" % (XS[64.0]["bot"], evf[0], evf[1]))
# decode attempts for x against clean constants
cands = dict(one=1.0, half=0.5, lnq_inv=H, N_over=1.0/NQ,
             fh11=float(fh1 @ fh1), fh01=float(fh0 @ fh1))
print("   decode x = %.4f vs candidates: %s"
      % (x[64.0], {k: round(v, 4) for k, v in cands.items()}))

# ---------------- Part 0b: the K-scan control ---------------------------------
print("\n[0b] K-SCAN CONTROL (032c): the three stations' domain bottoms vs KTRIG")
print("   KT |  S={inf,2} Q_perp   F1-interior     F2-rung Q_perp")
KSCAN = {}
for KT in (8, 12, 16):
    cls = build_class(KT)
    F = forms_for(cls, KQ79)
    Bc = null_space(np.vstack([cls["fh0"], cls["fh1"]]))
    def pb(M):
        Mp = Bc.T @ M @ Bc
        return float(np.linalg.eigvalsh((Mp+Mp.T)/2)[0])
    row = dict(Q2=pb(F["Q2"]), AF1=float(np.linalg.eigvalsh(F["AF1"])[0]),
               Qr=pb(F["Qr"][64.0]))
    KSCAN[KT] = row
    print("   %2d |   %+0.3e        %+0.3e      %+0.3e"
          % (KT, row["Q2"], row["AF1"], row["Qr"]))
r12 = KSCAN[12]
r8, r16 = KSCAN[8], KSCAN[16]
print("   co-movement ratios (KT 8 -> 16, per station):")
for k in ("Q2", "AF1", "Qr"):
    print("     %-4s : %.3f -> %.3f  (x%.2f)"
          % (k, r8[k]/r12[k] if r12[k] else float('nan'),
             r16[k]/r12[k] if r12[k] else float('nan'),
             (r16[k]/r8[k]) if r8[k] else float('nan')))
print("   READING (registered): common scaling = evaluation geometry (032c);")
print("   the in-cone statements remain construction-grade on their domains.")

json.dump(dict(part0a=dict(x={str(int(L)): x[L] for L in x},
                           anatomy={str(int(L)): dict(bot=XS[L]["bot"],
                                                      b2=XS[L]["b2"],
                                                      c0=XS[L]["c0"],
                                                      c1=XS[L]["c1"])
                                    for L in XS},
                           bottom_fixed=float(evf[0]), second_fixed=float(evf[1])),
               part0b={str(k): v for k, v in KSCAN.items()}),
          open(os.path.join(OUT, "080_boundary_kscan.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/080_boundary_kscan.json]")
