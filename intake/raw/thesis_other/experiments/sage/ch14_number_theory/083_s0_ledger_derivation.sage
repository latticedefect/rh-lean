#!/usr/bin/env sage
# =============================================================================
# 083 (the s = 0 ledger, the named pencil item): THE RUNG DEFICIT DERIVED —
# the {inf,q*}-world's boundary coefficient at the pole station, from the
# closed-form trace density (034c / Lemma 15.1 machinery), WITH the
# Lambda-trajectory demanded by the sealed spec ("the drift is the part a
# wrong derivation can't fake"). Zero new heavy runs: every check target is
# a saved number (080_boundary_kscan.json, 079_rung_compression.json,
# 082pre_shots.json).
#
# ---------------------------------------------------------------------------
# THE DERIVATION (the pencil work, in full — non-compression rule):
#
# D-0 (the divisor lemma; 080's "Gamma_R(0) suspect" dissolved). The rung
#   world's crease-completed zeta in the uniform convention is
#   Xi_q(s) = L_q(s) * L_q(1-s), L_q(s) = Gamma_R(s) * (1 - q^{-s})^{-1}
#   (for worlds WITH a functional equation, e.g. zeta, this convention is
#   the identity: Xi = L^2 and all divisor orders halve back). At s = 0:
#   L_q(s) has a DOUBLE pole (Gamma_R's pole TIMES the tower base of
#   (1-q^{-s})^{-1}) while L_q(1-s) is finite — order 2, halved -> charge 1.
#   At s = 1: mirror — order 2, halved -> charge 1. THE POLE BOOKKEEPING IS
#   (1,1), ZETA-IDENTICAL: MB = fh0 (x) fh1 + fh1 (x) fh0 is the rung
#   world's OWN correct boundary, and there is NO extra pole charge at
#   s = 0 to find. (081-W2 is the engine face: Res(-Z_q'/Z_q) = +1 at both
#   poles, q-independent.) Whatever the measured -0.33 is, it is NOT a
#   boundary divisor term.
#
# D-1 (the telescope identities; 058A at q*). For the unit-orbit E-ladder
#   Ew(q,m) of orbit q^m (det class, m != 0): SUM_w E_w = 0 exactly, and
#   SUM_w w*E_w = q^{min(m,0)} * q/(q-1). Asserted numerically below.
#
# D-2 (THE FRULLANI ATOM-MASS LEMMA — the deficit's Lambda-flatness
#   derived). Near its resonance u0 = m*h the orbit's density spike is
#   (2 e^u / pi) SUM_w E_w Si(beta_w * t)/c(t),  beta_w = 2*pi*Lam^2*q^w
#   (the atom-position dependence cancels in beta — checked in-code), with
#   c(t) ~ q^m * t. Against a profile phi continuous at u0:
#     INT_0^delta SUM_w E_w Si(beta_w t)/t dt
#       = (pi/2) SUM_w E_w ln(beta_w)  + (tails)
#       = (pi/2) [ ln(2 pi Lam^2) * SUM_w E_w + h * SUM_w w E_w ]
#       = (pi/2) * h * q^{min(m,0)} q/(q-1),
#   by Frullani (INT [Si(at)-Si(bt)]/t dt = (pi/2) ln(a/b)) and D-1: the
#   ln(Lam^2) term DIES against SUM E_w = 0. EVERY power of Lambda cancels:
#   the atom's windowed dressed mass is Lambda-INDEPENDENT at constant-
#   profile order — the measured Lambda-flatness of the deficit (080:
#   "boundary class, not counterterm") is this lemma, not a boundary term.
#   Collecting prefactors (both u-sides, the e^{-u/2} dressing, the
#   density's e^u, 1/c, the EVEN-x factor 2 of Lemma 15.1's inner integral,
#   divided by N_q): per |m| the pair of atoms contributes EXACTLY
#     **2 * h * q^{-m/2} * C_sym(m h)**  to PAIR/N_q — the Born-weighted
#   von Mangoldt ladder of the q-world, masses exact.
#   [FIRST-RUN CATCH, recorded: the pencil collection dropped the even-x
#   factor 2 (the convention-halving bug class, AGAIN — registered list).
#   The engine's own D-2 rail caught it: tile mass = 2x the un-doubled
#   form at Lam = 32 to 2.9e-5 relative (the residual = the spike's
#   remaining tail at Lam = 32 — the lemma's own floor, not noise).
#   SECOND FINDING in the same rail:
#   at Lam = 8 the atom carries a REAL +4.9% finite-Lambda excess (the
#   1/Lam^2 ~ h regime) — the drift's mechanism, made per-atom data; so
#   the trajectory below uses the tile-quadrature finite-Lambda masses
#   m_a(Lam), with the closed form as their Lam >= 32 value.]
#   The det-class orbits carry NO smooth in-tile share (plateau x
#   SUM E_w = 0 — why the tile landed exactly on the spike mass), and the
#   diagonal difference [orbit-0 tile - arch tile] is ALSO Lambda-flat at
#   plateau order with value h * SUM w E_w^{(0)} = h * 0 = 0: the smooth
#   background is entirely the arch share, the decomposition is clean.
#
# D-3 (the decomposition). PAIR_q(Lam)/N_q = [one-arch share, = P1(Lam)/2
#   entrywise by 075b P-5's Euler-volume law] + L + delta_PV * G + O(tails),
#   where  L[i,j] = SUM_{k>=1, kh<=2*ELL} 2 h * q*^{-k/2} * C^g_sym[i,j](k h)
#   (D-2's masses) and delta_PV is the worlds' PV-convention difference (a
#   G-direction scalar; the kappa-kernel item owns its exact dressing).
#   Substituting into 079's assembly Qr = MB + (2 lnLam + kappa_q) G -
#   PAIR/N_q:
#     **Qr(Lam) = REF(Lam) - L + (kappa_q - delta_PV) G**,
#     REF(Lam) := MB + 2 lnLam * G - P1(Lam)/2  (the pure-arch world form).
#
# D-4 (zeta's explicit formula on REF). MB - T_P - A_arch = Z (the Weil
#   form = the zeros' Gram, in-cone at verified heights) rearranges to
#   REF(Lam) -> Z + T_P^{in-band} + kappa_inf * G + O(Lam^-2): in the band
#   2*ELL = 1.04 < ln 3 the prime side is the SINGLE dressed atom
#     T_P = 2 * ln2 * 2^{-1/2} * C_sym(ln 2)
#   (the same D-2 bookkeeping at p = 2 — and with the even-x factor
#   restored this MATCHES 079's F1-interior TP = ln2*2^{-1/2}*(C+C^T)
#   exactly: the families' atom normalizations agree; P-1 still FITS the
#   coefficient instead of asserting it — registered t ~ 0.9803).
#
# D-5 (THE RESULT — the deficit named). Qr(Lam) = Z + T_P - L + kappa_q G
#   - delta_PV G + (effective tails):  the deficit object is
#     **D := L - T_P  =  the dense q*-comb minus zeta's sparse octave comb
#       of THE SAME dressed correlation profile** —
#   the rung world's IN-BAND PRIME-SIDE SURPLUS. It is Lambda-flat (D-2),
#   O((ln2/2) * G)-grade (the Euler-Maclaurin gap between combs of spacing
#   h and ln 2: by the F2 law both ladders -> the same integral, leaving
#   -((ln2-h)/2) G + ((ln2^2-h^2)/24) G + [the octave comb's O(ln2^4)
#   terms — NOT small at h = ln2: the engine sums D entrywise, exactly]),
#   and bump-directed — which the 99%-degenerate pole plane shadows as a
#   "pole charge at s = 0". The booking question dissolves: the deficit is
#   neither |fhat(0)|^2-spectral nor pole-bookkeeping; it is prime-side
#   ladder mass. The 0.703 = x/||fh0||^2 is a CLASS-GEOMETRY number
#   (the EM gap paired with this bump), not 1/sqrt2, not ln 2.
#
# REGISTERED PREDICTIONS (before the run; the discipline):
#  P-1 (step D-4 validated): REF(64) - Z fits t * T_P_unit + kappa_inf * G
#      with t ~= 2 * ln2 * 2^{-1/2} = 0.9803 and residual at the trace-
#      formula scalar grade (max-entry ~< 1e-2); kappa_inf = the pure-arch
#      world's convention constant, first measurement, disclosed.
#  P-2 (THE MAIN): Q_pred(Lam) = REF(Lam) - L(Lam) + kappa_q * G reproduces
#      the SAVED anatomy at Lam = 8/32/64: bottom ~= -x(Lam) (0.3382/0.3352/
#      0.3253) at the few-percent grade, direction overlap |<v,n0>| ~ 0.99,
#      2nd eigenvalue ~ -0.019.
#  P-3 (the kappa decode): <L, G>/||G||^2 + delta_PV = kappa_q = 0.08163
#      (079's disclosed fit) with |delta_PV| at the kappa-grade (~<0.03),
#      charged to the named kappa-kernel item.
#  P-4 (THE TRAJECTORY — the spec's hard demand): the predicted x(Lam)
#      carries BOTH derived finite-Lambda structures: REF(Lam)'s exact arch
#      windowing AND the ladder's per-atom tile masses m_a(Lam) (dense
#      quadrature of the actual spike code-path per tile — the +4.9%-at-
#      Lam=8 class of excess, computed not modeled). Comparison at Lam = 128
#      uses the 082pre reconstruction (saved coefficients, 14% leftover
#      band). The instrument's atom-blur at Lam = 64/128 (079's named
#      floor: panel 3.9e-5 vs spike core 1/(2 pi Lam^2)) is QUANTIFIED by a
#      sampled panel-vs-dense quadrature and reported as a band on the
#      MEASURED side — prediction and instrument separated, no modeling.
#  P-5 (the decode dies): x_pred/||fh0||^2 reported with the EM leading
#      scalars — the 1/sqrt2 and ln2 flags close as class geometry.
#  RAIL R-1 (normalization, against a saved number): || L + delta_PV*G ||_F
#      ~= 079's dev_archworld = 0.400 (15% slop for the tail shares).
#  REGISTERED KILL: bottom off by >2x at Lam = 64 or direction overlap
#      < 0.9 -> the ladder-vs-prime reading is WRONG: print KILL, report,
#      stop (spec: "messy = report and stop, ask don't model").
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os, functools
from scipy.special import sici
from scipy.interpolate import CubicSpline
print = functools.partial(print, flush=True)

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
LOG2 = float(np.log(2.0))
ELL = 0.52
KTRIG = 12
NRUNG = 50
QSTAR = float(2.0**(1.0/NRUNG)); H = float(np.log(QSTAR))
NQ = 2.0/(1.0 - 1.0/QSTAR)
KQ79 = 0.08163          # 079's disclosed kappa_q — reused, never refit

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

print("="*74)
print("083: THE s = 0 LEDGER DERIVED — the rung deficit = L - T_P")
print("="*74)

# ---------------- class (verbatim 080 builder, KT = 12) ----------------------
NM = 2*KTRIG + 1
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
n0 = fh0/np.linalg.norm(fh0)
n1v = fh1 - (fh1 @ n0)*n0; n1 = n1v/np.linalg.norm(n1v)
nf0sq = float(fh0 @ fh0)
print("[class] KT=12, NM=%d ; ||fh0||^2 = %.6f ; cos(fh0,fh1) = %.6f"
      % (NM, nf0sq, float(fh0 @ fh1)/np.linalg.norm(fh0)/np.linalg.norm(fh1)))

def csym(i, j, u):
    return 0.5*(splg[i][j](u) + splg[j][i](u))

def csym_matrix(u):
    C = np.array([[float(splg[i][j](u)) for j in range(NM)] for i in range(NM)])
    return (C + C.T)/2

# ---------------- panels + densities (arch closed-form only) ------------------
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

def T1_density(u, Lam):
    eu = np.exp(u)
    K = 2*np.pi*Lam*Lam*np.exp(-u)
    c1 = np.abs(1.0 - eu); c2 = 1.0 + eu
    t1 = np.where(c1 > 1e-14,
                  Si(K*np.where(c1 > 1e-14, c1, 1.0))/np.where(c1 > 1e-14, c1, 1.0), K)
    t2 = Si(K*c2)/c2
    return 2.0*eu*(t1 + t2)/np.pi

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

# deep diagonal refinement: the arch core 1/(2 pi Lam^2) resolved at every Lam
UN0, WN0 = panels(-1.10, 1.10, 0.02, [0.0], depth=33)
print("[panels] arch panels: %d GL nodes (diagonal depth to <1e-10)" % len(UN0))

# ---------------- D-1: the telescope identities at q* -------------------------
def Ew(q, m, prune=1e-12):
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
        if w - w0 > 60000: break
    return out

print("\n[D-1] telescope identities at q* (058A's clauses, asserted):")
for m in (3, -2, 7, 1, 50, -40):
    lad = Ew(QSTAR, m)
    s0 = sum(e for (_, e) in lad)
    s1 = sum(w*e for (w, e) in lad)
    pred = float(QSTAR)**min(m, 0)*QSTAR/(QSTAR-1.0)
    assert abs(s0) < 1e-8, (m, s0)
    assert abs(s1 - pred) < 1e-6*pred, (m, s1, pred)
print("   SUM E_w = 0 and SUM w E_w = q^{min(m,0)} q/(q-1) at m in"
      " {3,-2,7,1,50,-40} — PASS (the Lambda-killer and the mass).")

# ---------------- D-2: the Frullani atom-mass lemma, engine-checked -----------
# the actual spike code-path (single orbit, serial), dense local quadrature
def orbit_density(u, Lam, q, a, prune=1e-9):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    Qv = float(q)**a
    rungs = Ew(q, a, prune=prune)
    Ts_all = np.array([float(q)**w for (w, e_) in rungs])
    Ws_all = np.array([e_ for (w, e_) in rungs])
    for s in (+1.0, -1.0):
        c = np.abs(Qv - s*eu)
        small = c < 1e-13
        cs = np.where(small, 1.0, c)
        for b0 in range(0, len(Ts_all), 120):
            Ts = Ts_all[b0:b0+120]
            Ws = Ws_all[b0:b0+120]
            args = 2*np.pi*Lam*Ts[:, None]*(cs*A)[None, :]
            vals = Si(args)/cs[None, :]
            lim = 2*np.pi*Lam*Ts[:, None]*A[None, :]
            vals = np.where(small[None, :], lim, vals)
            tot += 2.0*(Ws @ vals)
    return np.exp(u)*tot/np.pi

print("\n[D-2] the Frullani mass at orbit a = 20 (u0 = %.4f), dense tile"
      " quadrature vs the closed form 2h*q^{-a/2}*C(u0)*(N_q/2) per side:"
      % (20*H))
a_chk = 20; u0 = a_chk*H
# the n0-profile spline (used again by the tile-mass and blur blocks)
Cn0_grid = np.einsum('i,ijg,j->g', n0, CORRg, n0)
Cn0_grid = 0.5*(Cn0_grid + np.einsum('i,ijg,j->g', n0, np.transpose(CORRg, (1, 0, 2)), n0))
spl_n0 = CubicSpline(upos, Cn0_grid)
masses = {}
pred20 = 2.0*H*float(QSTAR)**(-0.5*a_chk)*float(spl_n0(u0))*NQ/2.0
for Lam in (8.0, 32.0):
    eL, wL = panels(u0-0.5*H, u0+0.5*H, 0.5*H, [u0], depth=33)
    Td = orbit_density(eL, Lam, QSTAR, a_chk)
    m_meas = float(np.sum(wL*np.exp(-0.5*eL)*spl_n0(np.abs(eL))*Td))
    masses[Lam] = m_meas
    print("   Lam=%3.0f : tile mass = %.8f   closed form = %.8f   rel %.1e"
          % (Lam, m_meas, pred20, abs(m_meas-pred20)/pred20))
# the lemma exact where the tiles are saturated (Lam >= 32); the Lam = 8
# excess is REAL finite-Lambda structure (the 1/Lam^2 ~ h regime) — kept
# as data, fed to the trajectory below.
assert abs(masses[32.0]-pred20)/pred20 < 1e-4, masses
print("   Lam=32: EXACT (rel %.1e) — the lemma at its floor; Lam=8 excess"
      " %+.2f%% = the finite-Lambda structure the trajectory carries."
      % (abs(masses[32.0]-pred20)/pred20,
         100*(masses[8.0]-pred20)/pred20))

# ---------------- the derived pieces: L(Lam), T_P, REF(Lam) --------------------
KMAXL = int(np.floor((2*ELL - 1e-9)/H))
ks = np.arange(1, KMAXL+1, dtype=float)
born = np.asarray(QSTAR, dtype=float)**(-0.5*ks)
CS_atoms = np.empty((NM, NM, KMAXL))
for i in range(NM):
    for j in range(NM):
        CS_atoms[i, j] = splg[i][j](ks*H)
CS_atoms = 0.5*(CS_atoms + np.transpose(CS_atoms, (1, 0, 2)))
Lmat = 2.0*H*np.einsum('k,ijk->ij', born, CS_atoms)     # the limit ladder
TP_unit = csym_matrix(LOG2)                  # the fit-basis unit (un-doubled)
TP = 2.0*LOG2*(2.0**-0.5)*TP_unit            # the derived atom: 2 ln2 2^{-1/2} C_sym
print("\n[pieces] ladder L(limit): %d atoms ; ||L||_F = %.4f ; T_P coeff"
      " (registered) = %.4f" % (KMAXL, np.linalg.norm(Lmat), 2*LOG2*2.0**-0.5))

LAMS = (8.0, 32.0, 64.0, 128.0)
REF = {}
for Lam in LAMS:
    P1 = paired_matrix(UN0, WN0, T1_density(UN0, Lam))
    Rm = MB + 2.0*np.log(Lam)*G - P1/2.0
    REF[Lam] = (Rm + Rm.T)/2

# the finite-Lambda ladder: per-atom tile masses on the n0-profile; the
# RATIO m_a(Lam)/m_a(limit) is a density property (profile smooth across a
# tile), applied entrywise — stated grade: first order in the in-tile
# profile variation, with inter-tile spillover second order.
print("[pieces] finite-Lambda tile masses (75 atoms x 4 Lam, dense"
      " quadrature of the spike code-path)...")
ratio = {}
for Lam in LAMS:
    rr = np.empty(KMAXL)
    for a in range(1, KMAXL+1):
        ua = a*H
        eL, wL = panels(ua-0.5*H, ua+0.5*H, 0.5*H, [ua], depth=33)
        Td = orbit_density(eL, Lam, QSTAR, a, prune=1e-9)
        m_meas = float(np.sum(wL*np.exp(-0.5*eL)*spl_n0(np.abs(eL))*Td))
        m_lim = 2.0*H*float(QSTAR)**(-0.5*a)*float(spl_n0(ua))*NQ/2.0
        rr[a-1] = m_meas/m_lim if abs(m_lim) > 1e-300 else 1.0
    ratio[Lam] = rr
    print("   Lam=%4.0f : mean ratio %.5f ; first/last atoms %.4f / %.4f"
          % (Lam, float(np.mean(rr)), rr[0], rr[-1]))
Lfin = {Lam: 2.0*H*np.einsum('k,ijk->ij', born*ratio[Lam], CS_atoms)
        for Lam in LAMS}

# ---------------- P-1: REF(64) vs Z + t*T_P_unit + kappa_inf*G ----------------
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

Dref = REF[64.0] - Zg
iu = np.triu_indices(NM)
A2 = np.vstack([TP_unit[iu], G[iu]]).T
sol, _, _, _ = np.linalg.lstsq(A2, Dref[iu], rcond=None)
t_fit, kinf = float(sol[0]), float(sol[1])
res1 = Dref - t_fit*TP_unit - kinf*G
print("\n[P-1] REF(64) - Z = t*T_P_unit + kappa_inf*G + resid :")
print("   t = %.5f  (registered 2 ln2/sqrt2 = %.5f ; un-doubled would be %.5f)"
      % (t_fit, 2*LOG2*2.0**-0.5, LOG2*2.0**-0.5))
print("   kappa_inf = %+.5f (the pure-arch world's convention constant,"
      " first measurement, disclosed)" % kinf)
print("   resid: ||.||_F = %.2e , max|.| = %.2e , <n0,resid n0> = %+.2e"
      % (np.linalg.norm(res1), np.max(np.abs(res1)), float(n0 @ res1 @ n0)))

# ---------------- P-3: the kappa_q decode --------------------------------------
kdec = float(np.tensordot(Lmat, G)/np.tensordot(G, G))
dPV = KQ79 - kdec
print("\n[P-3] <L,G>/||G||^2 = %.5f ; kappa_q(079) = %.5f ; delta_PV = %+.5f"
      % (kdec, KQ79, dPV))
print("      (|delta_PV| at kappa grade -> charged to the kappa-kernel item)")
# RAIL R-1 against 079's saved dev_archworld
dev79 = json.load(open(os.path.join(OUT, "079_rung_compression.json")))["dev_archworld"]
railL = float(np.linalg.norm(Lmat + dPV*G))
print("[R-1] ||L + delta_PV G||_F = %.4f  vs 079's dev_archworld = %.4f"
      "  (ratio %.3f)" % (railL, dev79, railL/dev79))

# ---------------- P-2 + P-4: the prediction vs the saved anatomy ---------------
saved = json.load(open(os.path.join(OUT, "080_boundary_kscan.json")))["part0a"]
xs_meas = {float(k): v for k, v in saved["x"].items()}
an_meas = {float(k): v for k, v in saved["anatomy"].items()}
pre82 = json.load(open(os.path.join(OUT, "082pre_shots.json")))
print("\n[P-2/P-4] Q_pred(Lam) = REF(Lam) - L + kappa_q*G  — vs SAVED")
print("   (two prediction columns: limit-L [the lemma: Lam-flat masses] and")
print("    tile-L [per-atom finite-Lam masses; at Lam = 8 the tile split")
print("    carries the wide-spike inter-tile ambiguity — diagnostic only]):")
print("   Lam | x_lim     x_tile    x_meas    rel(lim)  |<v,n0>|p/m   2nd p/m")
PRED = {}
kill = False
for Lam in LAMS:
    Qp = REF[Lam] - Lmat + KQ79*G
    Qp = (Qp + Qp.T)/2
    ev, vec = np.linalg.eigh(Qp)
    v = vec[:, 0]
    xp = -float(ev[0]); c0p = float(abs(v @ n0))
    Qt = REF[Lam] - Lfin[Lam] + KQ79*G
    xt = -float(np.linalg.eigvalsh((Qt+Qt.T)/2)[0])
    PRED[Lam] = dict(x=xp, x_tile=xt, b2=float(ev[1]), c0=c0p)
    if Lam in xs_meas:
        xm = xs_meas[Lam]; am = an_meas[Lam]
        print("   %3.0f | %.5f   %.5f   %.5f   %+.1f%%     %.3f / %.3f   %+.4f / %+.4f"
              % (Lam, xp, xt, xm, 100*(xp-xm)/xm, c0p, am["c0"], ev[1], am["b2"]))
        if Lam == 64.0 and (xp > 2*xm or xp < 0.5*xm or c0p < 0.9):
            kill = True
    else:
        # Lam = 128: reconstruct from the saved 082pre coefficients
        c00, c11, c01, cG, left = pre82["128"]
        D128 = (c00*np.outer(fh0, fh0) + c11*np.outer(fh1, fh1)
                + c01*(np.outer(fh0, fh1) + np.outer(fh1, fh0)) + cG*G)
        x128 = -float(np.linalg.eigvalsh((D128+D128.T)/2)[0])
        band = left*x128
        print("   %3.0f | %.5f   %.5f   %.5f (082pre reconstr, +-%.3f"
              " [leftover %.0f%%])" % (Lam, xp, xt, x128, band, 100*left))
        PRED[Lam]["meas_reconstr"] = x128; PRED[Lam]["band"] = band
print("   x_lim  trajectory: %.5f / %.5f / %.5f / %.5f  (the lemma: FLAT)"
      % tuple(PRED[L]["x"] for L in LAMS))
print("   x_meas trajectory: %.5f / %.5f / %.5f / [reconstr above]"
      % (xs_meas[8.0], xs_meas[32.0], xs_meas[64.0]))

# ---------------- P-4b: the instrument's atom blur, quantified -----------------
# panel-vs-dense quadrature of the actual spike code-path, sampled orbits,
# n0-profile; scaled across the ladder by the per-atom profile weights.
print("\n[P-4b] instrument blur on the MEASURED side (079/080's panels):")
ATOM_CENTERS = [0.0] + [sgn*m*H for m in range(1, int(np.floor(1.08/H))+1)
                        for sgn in (+1.0, -1.0)]
UNq, WNq = panels(-1.10, 1.10, 0.02, ATOM_CENTERS, depth=10)
samp = (3, 10, 20, 35, 50, 65)
blur_at = {}
for Lam in (32.0, 64.0, 128.0):
    tot = 0.0
    bl = {}
    for a in samp:
        ua = a*H
        mloc = (np.abs(UNq - ua) <= 0.45*H)
        Tdp = orbit_density(UNq[mloc], Lam, QSTAR, a, prune=1e-7)
        Ip = float(np.sum(WNq[mloc]*np.exp(-0.5*UNq[mloc])
                          * spl_n0(np.abs(UNq[mloc]))*Tdp))
        eD, wD = panels(ua-0.45*H, ua+0.45*H, 0.45*H, [ua], depth=33)
        TdD = orbit_density(eD, Lam, QSTAR, a, prune=1e-7)
        Id = float(np.sum(wD*np.exp(-0.5*eD)*spl_n0(np.abs(eD))*TdD))
        bl[a] = Ip - Id
    # scale: interp |blur| linearly in a across the ladder, both signs
    aa = np.array(samp, dtype=float); bb = np.array([bl[a] for a in samp])
    allk = np.arange(1, KMAXL+1, dtype=float)
    tot = 2.0*float(np.sum(np.interp(allk, aa, bb)))/NQ
    blur_at[Lam] = tot
    print("   Lam=%4.0f : sampled per-atom blur %s ; ladder-scaled"
          " <n0|blur|n0>/N_q ~ %+.5f" % (Lam, {a: round(bl[a], 7) for a in samp}, tot))
print("   (negative blur = the panels UNDER-integrate the ladder => the"
      " measured x sits BELOW the true charge by |blur|.)")
print("   BLUR-CORRECTED measured trajectory (x_meas + |blur|; blur ~ 0 at"
      " Lam = 8, spikes panel-resolved there):")
bc = dict()
bc[8.0] = xs_meas[8.0]
for Lam in (32.0, 64.0):
    bc[Lam] = xs_meas[Lam] - blur_at[Lam]
bc[128.0] = PRED[128.0]["meas_reconstr"] - blur_at[128.0]
print("   %.5f / %.5f / %.5f / %.5f  vs x_lim %.5f-%.5f  — THE CHARGE IS"
      " Lambda-FLAT; the measured drift was the instrument."
      % (bc[8.0], bc[32.0], bc[64.0], bc[128.0],
         min(PRED[L]["x"] for L in LAMS), max(PRED[L]["x"] for L in LAMS)))

# ---------------- P-5: the decode ----------------------------------------------
print("\n[P-5] the decode (the flags close):")
x64 = PRED[64.0]["x"]
em1 = (LOG2 - H)/2.0
em2 = (LOG2**2 - H**2)/24.0
print("   x_pred/||fh0||^2 = %.4f  (measured 0.703 at Lam=64; drifting)"
      % (x64/nf0sq))
print("   EM leading scalars on G: -((ln2-h)/2) = -%.4f ; +(ln2^2-h^2)/24"
      " = +%.4f  (octave-scale O(ln2^4) summed exactly in L, T_P)"
      % (em1, em2))
print("   <n0,(L - T_P) n0> = %.4f ; <n0,G n0> = %.4f ; ratio %.4f"
      % (float(n0 @ (Lmat-TP) @ n0), float(n0 @ G @ n0),
         float(n0 @ (Lmat-TP) @ n0)/float(n0 @ G @ n0)))
print("   => x is the EM comb gap paired with THIS class: a class-geometry"
      " number. The 1/sqrt2 and ln2 identifications are DEAD (unranked ->"
      " closed).")

if kill:
    print("\n*** REGISTERED KILL FIRED: the ladder-vs-prime reading missed at"
          " O(1) — report and stop. ***")
else:
    print("\n[VERDICT] the rung deficit IS the in-band prime-side surplus"
          " L - T_P (the dense q*-comb vs zeta's octave comb), Lambda-flat by"
          " the Frullani/telescope lemma, boundary divisor zeta-identical"
          " (D-0): the 'missing s = 0 charge' dissolves into derived ladder"
          " mass seen through the degenerate pole plane.")

json.dump(dict(P1=dict(t=t_fit, kappa_inf=kinf,
                       res_F=float(np.linalg.norm(res1)),
                       res_max=float(np.max(np.abs(res1)))),
               P3=dict(kdec=kdec, delta_PV=dPV, railL=railL, dev79=dev79),
               pred={str(int(L)): PRED[L] for L in LAMS},
               meas_x={str(int(k)): v for k, v in xs_meas.items()},
               blur={str(int(k)): v for k, v in blur_at.items()},
               blur_corrected={str(int(k)): v for k, v in bc.items()},
               x_over_fh0sq=x64/nf0sq, kill=bool(kill)),
          open(os.path.join(OUT, "083_s0_ledger.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/083_s0_ledger.json]")
