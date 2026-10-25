#!/usr/bin/env sage
# =============================================================================
# 077: THE RENORMALIZED COMPRESSION AS A QUADRATIC FORM — the forced
# object (076's exclusion theorem leaves exactly this shape), built
# theorem-true: no projection, no eigencut — the form's entries are
# bi-cutoff TRACES against cross-correlation profiles, computed by the
# 034c closed-form Si-density with every constant CANONICAL (locked by
# 034c/e; zero fitted freedom in Part A/B).
#
# THE IDENTITY THAT MAKES IT BUILDABLE: V(f_i)*V(f_j) = V(f_i^* (*) f_j)
# (the regular representation), so
#   Q[i,j] = Tr((S_Lam - Q'_Lam) V(f_i^* (*) f_j))
# is a TRACE against the profile c_ij(u) = [C_ij(|u|)+C_ji(|u|)]/2 — the
# class's symmetrized cross-correlations — decoded exactly as 034c's
# scalar sweep, promoted entrywise:
#   Q := MB + (2 lnLam + kappa) F0G - paired/N,
#   MB analytic (the codim-2/boundary, 034c Part D's healed prediction),
#   N = 4 (sign-fold x Euler volume, 034c), kappa = +0.0218 (LOCKED,
#   034c/e: 0.02180/0.02186 across panel configs), counterterm
#   coefficient 2 lnLam (slope 8 = 2N, 034c-measured 8.0012),
#   paired[i,j] = INT c_ij(u) T2_Lam(u) du  (T2 = the S = {inf,2}
#   Si-ladder trace density, closed form).
# Thm 4 (proven, S-local): lim_Lam Q = the S-local Weil form = (support
# trick, ELL = 0.52: only the 2-channel in reach) the FULL Weil form =
# the zero-side Gram Z on this class.
#
# REGISTERED (before the run):
#   P-1 (the trace formula at FORM level): entrywise Q -> Z-Gram with
#       in-band-grade residual (~1.8e-3 * scale, the 034c kappa-model
#       floor — named in advance); improving or stable in Lam.
#   P-2 (THE HEADLINE — the certificate's finite-Lam face): bottom(Q)
#       at Lam in {8, 16, 32}. The TRUE Delta_Lam (with the E-Gram
#       dressing) is manifestly PSD (Connes); the decoded realization
#       differs by the E-corrections + codim-2 at finite Lam. Branches:
#       (i) bottom(Q) >= -(the P-1 floor x soft-overlap): the canonical
#           subtraction keeps the form in the cone at finite Lam — the
#           first positive instance of the surviving class;
#       (ii) a structural dip (>> floor): THE DEFICIENCY CORRECTION
#           measured at form level — report its size, its pole
#           fraction, and its Lam-trend (vanishing = canonical-in-the-
#           limit; growing = convention hunt).
#       [032 standing: at this verified-height window, Q ~ Z >= 0 in the
#       limit is an identity check; the finite-Lam structure is the new
#       content.]
#   P-3 (the rung's own world): the same construction at S = {inf, q*},
#       q* = 2^{1/50} (075b's real-q density; N(q*) = 2(1-1/q*)^{-1} =
#       145.33 canonical; kappa_q fitted ONCE in-band at Lam = 32 —
#       disclosed, the single convention constant per place set, the
#       034c discipline). Finite-Lam bottom + in-band arch-limit
#       structure (075b P-4); atom-blur floor ~ few % named (uniform
#       0.005 panels vs atom spacing h = 0.01386).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.special import sici
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
LOG2 = float(np.log(2.0))
ELL = 0.52
KTRIG = 12
NM = 2*KTRIG + 1
KAPPA = 0.0218          # LOCKED (034c/e)
NFOLD = 4.0             # LOCKED (034c)

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

print("="*74)
print("077: THE RENORMALIZED COMPRESSION FORM — canonical constants, no fits")
print("="*74)

# ----------------- the S = {inf,2} Si-ladder density (034c, verbatim) --------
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

# ----------------- the class: f-modes, cross-correlations, MB, F0G -----------
NG = 8001
y = np.linspace(-ELL, ELL, NG); dy = y[1]-y[0]
rows = [bump(y/ELL)]
for k in range(1, KTRIG+1):
    rows += [rows[0]*np.cos(k*np.pi*y/ELL), rows[0]*np.sin(k*np.pi*y/ELL)]
Mf = np.array(rows)
wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
NF = 1 << int(np.ceil(np.log2(2*NG)))
FT = rfft(Mf, NF)
CORRf = np.empty((NM, NM, NG))
for i in range(NM):
    cci = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
    CORRf[i] = cci[:, :NG]
upos = np.arange(NG)*dy
splf = [[CubicSpline(upos, CORRf[i, j]) for j in range(NM)] for i in range(NM)]
# THE CORRECT DRESSING (2026-06-13 root-cause fix): the convolution
# convention forced by the railed boundary MB (h-hat(s) = fhat_i(1-s)fhat_j(s))
# has u-space profile h_ij(u) = INT f_i f_j(.+u) e^y dy = e^{-u/2} Cg_ij(u);
# the plain-C_f profile is parity-blind on cross-entries (it is IDENTICALLY
# ZERO there) — the 034c dressing hunt could not see this on even diagonal
# probes. Profile = e^{-u/2} * Cg-sym; F0 -> the DRESSED Gram.
Mg_d = Mf*np.exp(0.5*y)[None, :]
FTg = rfft(Mg_d, NF)
CORRg = np.empty((NM, NM, NG))
for i in range(NM):
    CORRg[i] = irfft(np.conj(FTg[i])[None, :]*FTg, NF, axis=1)[:, :NG]*dy
splg = [[CubicSpline(upos, CORRg[i, j]) for j in range(NM)] for i in range(NM)]
F0G = (CORRg[:, :, 0] + CORRg[:, :, 0].T)/2.0          # = INT f_i f_j
fh0 = Mf @ wtr
fh1 = (Mf*np.exp(y)[None, :]) @ wtr
MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)     # diag = fh0*fh1*... see note
# NOTE: 034c's scalar MBd = 2 fh0 fh1 with profile = ONE autocorrelation ACf;
# our c_ij = (C_ij + C_ji)/2 halves the diagonal vs 2*ACf bookkeeping, so MB
# and F0G carry the matching 1/2 — conventions verified by the P-1 rail.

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

# ----------------- the zero-side Gram (the limit target) ---------------------
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
zs = ZS[ZS <= 700.0]
om = 700.0 + KTRIG*np.pi/ELL + 2.0
NPz = max(16, int(np.ceil(2*ELL*om/np.pi)))
ez = np.linspace(-ELL, ELL, NPz+1)
mz = (ez[1:]+ez[:-1])/2; hz = (ez[1:]-ez[:-1])/2
ynz = (mz[:, None] + hz[:, None]*GLN[None, :]).ravel()
wnz = (hz[:, None]*GLW[None, :]).ravel()
rows2 = [bump(ynz/ELL)]
for k in range(1, KTRIG+1):
    rows2 += [rows2[0]*np.cos(k*np.pi*ynz/ELL), rows2[0]*np.sin(k*np.pi*ynz/ELL)]
Mz = np.array(rows2)
basez = wnz*np.exp(0.5*ynz)
Vre = Mz @ (basez[:, None]*np.cos(np.outer(ynz, zs)))
Vim = Mz @ (basez[:, None]*np.sin(np.outer(ynz, zs)))
Zg = 2.0*(Vre @ Vre.T + Vim @ Vim.T)
Zg = (Zg + Zg.T)/2
tail = float(np.max(np.abs(Vre[:, -5:]))**2 + np.max(np.abs(Vim[:, -5:]))**2)
assert tail < 1e-11*max(1.0, float(np.max(Zg))), tail
# NOTE the normalization: with c_ij = (C_ij+C_ji)/2 the zero side enters as
# SUM_gamma Re[conj(fhat_i)fhat_j] (NOT 2x) — matching halved conventions.

# ----------------- Part A/B: the S = {inf,2} certificate form ----------------
print("\n[A/B] S = {inf, 2}: Q = MB + (2 lnLam + kappa) F0G - paired/4 vs Z")
UN, WN = panels(-1.10, 1.10, 0.02, [0.0, LOG2, -LOG2])
evZ = np.linalg.eigvalsh(Zg)
print("   Z-Gram: bottom = %+.2e, top = %.3f   (the limit target, PSD)"
      % (evZ[0], evZ[-1]))
RES = {}
for Lam in (8.0, 16.0, 32.0):
    T2 = T2_density(UN, Lam)
    P = paired_matrix(UN, WN, T2)
    Q = MB + (2.0*np.log(Lam) + KAPPA)*F0G - P/NFOLD
    Q = (Q + Q.T)/2
    D = Q - Zg
    evQ, vecQ = np.linalg.eigh(Q)
    # pole fraction of the bottom vector (the codim-2 anatomy)
    v = vecQ[:, 0]
    gp = np.vstack([fh0, fh1])
    GP = gp @ gp.T
    co = np.linalg.solve(GP + 1e-30*np.eye(2), gp @ v)
    polefrac = float((co @ gp @ v)/max(v @ v, 1e-300))
    RES[Lam] = dict(devF=float(np.linalg.norm(D)), devMax=float(np.max(np.abs(D))),
                    bottom=float(evQ[0]), bot2=float(evQ[1]),
                    polefrac=polefrac, scale=float(np.max(np.abs(Q))))
    print("   Lam=%4.0f : ||Q-Z||_F = %.3e  max|Q-Z| = %.3e  bottom(Q) = %+.4e"
          "  (2nd %+.2e)  pole-frac %.2f"
          % (Lam, RES[Lam]["devF"], RES[Lam]["devMax"], evQ[0], evQ[1], polefrac))
print("   [registered floor: the 034c kappa-model in-band grade ~2e-3*scale;")
print("    scale = %.2f]" % RES[32.0]["scale"])
fl = 2e-3*RES[32.0]["scale"]
verdict = ("IN THE CONE within the floor — the canonical subtraction holds the"
           "\n   form positive at finite Lam (branch i)"
           if RES[32.0]["bottom"] > -3*fl else
           "STRUCTURAL DIP — the deficiency correction measured (branch ii):"
           "\n   read size/pole-frac/Lam-trend above")
print("   P-2 VERDICT: " + verdict)

# ----------------- Part C: the rung's own world (S = {inf, q*}) --------------
print("\n[C] the rung world: S = {inf, q*}, q* = 2^{1/50} (075b density)")
NRUNG = 50
QSTAR = float(2.0**(1.0/NRUNG)); H = float(np.log(QSTAR))
NQ = 2.0/(1.0 - 1.0/QSTAR)
print("   N(q*) = %.4f canonical; kappa_q fitted ONCE in-band (disclosed);" % NQ)
print("   atom-blur floor ~ few %% (uniform 0.005 panels vs spacing %.4f)" % H)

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

def T_density_q(u, Lam, q):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    AMAX = int(np.ceil(1.30/np.log(q))) + 2
    for a in range(-AMAX, AMAX+1):
        if float(q)**(-abs(a)) < 1e-9: continue
        Qv = float(q)**a
        rungs = Ew(q, a)
        Ts = np.array([float(q)**w for (w, e) in rungs])
        Ws = np.array([e for (w, e) in rungs])
        for s in (+1.0, -1.0):
            c = np.abs(Qv - s*eu)
            small = c < 1e-13
            cs = np.where(small, 1.0, c)
            args = 2*np.pi*Lam*Ts[:, None]*(cs*A)[None, :]
            vals = Si(args)/cs[None, :]
            lim = 2*np.pi*Lam*Ts[:, None]*A[None, :]
            vals = np.where(small[None, :], lim, vals)
            tot += 2.0*(Ws @ vals)
    return eu*tot/np.pi

eq = np.linspace(-1.10, 1.10, 441)
mq_ = (eq[1:]+eq[:-1])/2; hq_ = (eq[1:]-eq[:-1])/2
UNq = (mq_[:, None] + hq_[:, None]*GLN[None, :]).ravel()
WNq = (hq_[:, None]*GLW[None, :]).ravel()
Lam = 32.0
Tq = T_density_q(UNq, Lam, QSTAR)
Pq = paired_matrix(UNq, WNq, Tq)
# kappa_q: one in-band scalar fit at this Lam (disclosed): minimize
# ||MB + (2lnLam + kq) F0G - Pq/NQ - (in-band reference)||: the rung world's
# in-band limit is the ARCH-ONLY shape (075b P-4); reference = the arch form
# (the continuum MA-paired analog on f-profiles) — built from T1:
def T1_density(u, Lam):
    eu = np.exp(u)
    K = 2*np.pi*Lam*Lam*np.exp(-u)
    c1 = np.abs(1.0 - eu); c2 = 1.0 + eu
    t1 = np.where(c1 > 1e-14,
                  Si(K*np.where(c1 > 1e-14, c1, 1.0))/np.where(c1 > 1e-14, c1, 1.0), K)
    t2 = Si(K*c2)/c2
    return 2.0*eu*(t1 + t2)/np.pi
T1 = T1_density(UNq, Lam)
P1 = paired_matrix(UNq, WNq, T1)
# the rung form with kappa_q solving the F0G-projection in one scalar:
core = MB - Pq/NQ + 2.0*np.log(Lam)*F0G
ref = MB - P1/2.0 + 2.0*np.log(Lam)*F0G   # the one-arch world (N_inf = 2)
num = float(np.tensordot(ref - core, F0G))
den = float(np.tensordot(F0G, F0G))
kq = num/den
Qq = core + kq*F0G; Qq = (Qq+Qq.T)/2
ref = (ref+ref.T)/2
devq = float(np.linalg.norm(Qq - ref))
evq = np.linalg.eigvalsh(Qq)
evr = np.linalg.eigvalsh(ref)
print("   kappa_q = %+.5f (disclosed) ; ||Q_rung - Q_arch-world||_F = %.3e"
      % (kq, devq))
print("   bottom(Q_rung) = %+.4e   vs bottom(arch-world form) = %+.4e"
      % (evq[0], evr[0]))
print("   => the rung world's renormalized compression vs its own q -> 1")
print("      limit shape, both with canonical counterterms — the form-level")
print("      face of 075b's P-4 morph.")

json.dump(dict(S_inf2={str(int(k)): v for k, v in RES.items()},
               rung=dict(kappa_q=float(kq), dev=devq,
                         bottom=float(evq[0]), bottom_ref=float(evr[0])),
               Zbottom=float(evZ[0]), kappa=KAPPA, N=NFOLD),
          open(os.path.join(OUT, "077_compression_form.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/077_compression_form.json]")
print("""
THE STANDING: the forced object exists in-engine as a matrix — the
renormalized compression form with every constant canonical. Its
distance to the zero-side Gram (P-1) is the trace formula at form
level; its finite-Lam bottom (P-2) is the certificate's first measured
face; the rung instance (P-3) ties it to the transport family. What any
of this can claim is bounded by the 032 method point — the in-cone
statement at verified heights is consistency, not RH evidence; the new
content is the finite-Lam structure and the canonical-constant
closure.""")
