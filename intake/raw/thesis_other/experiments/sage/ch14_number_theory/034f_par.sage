#!/usr/bin/env sage
# =============================================================================
# 034f: THE S-TOWER DILUTION — first measurement along the gap's own axis.
#
# THE ATTACK. Connes Thm 5's gap is the ALL-PLACES, Lambda->inf limit of the
# exhibited trace density (034c/d). The S-tower decode showed each place p
# joins by multiplying the normalization by its local Euler volume:
#     N_S = 2 * PROD_{p in S} (1 - 1/p)^{-1}     (measured: 4 at {2}, 6 at {2,3})
# By MERTENS, N_S ~ 2 e^gamma log(p_max) DIVERGES as S -> all primes, while
# the window class's Weil functional (the zero Gram Z) is FIXED. The
# compression's manifest positivity therefore DILUTES per unit normalization
# along the S-axis — and the open inch (the uniformity of the o(1) in the
# finite-S -> global limit) becomes a measurable scaling question:
#     how do the convention constant kappa_S and the residual floor scale
#     with N_S at FIXED probes?
# Uniform (S-stable) => the limit is tamer than feared; growing with N_S =>
# the obstruction is quantified — either way it is the first data on the
# actual gap axis (every prior receipt varied Lambda at fixed S).
#
# DESIGN.
# Part A (the dilution table): FIXED probes (ELL = 0.52, the 034c class —
#   only n = 2 in Weil reach), S-tower {2}, {2,3}, {2,3,5} at Lambda = 32.
#   Places 3 and 5 contribute NO Weil terms on this class (support trick) —
#   only normalization + their orbit/ladder geometry. Per S: affine decode
#   alpha_S (vs N_S prediction), parameter-free kappa_S + in-band rms +
#   sub-band dev with N_S FIXED to the prediction.
# Part B (the third atom): probe-free atom scan at Lambda = 32 for the
#   {2,3,5} engine: expect Lambda(p)*N_S at log 2, log 3, log 5 (ratio
#   log5/log2 = 2.3219 parameter-free), ZERO at the mixed lags log 6,
#   log 10, log 15, log(5/2) (the unit-class telescope, now 3D).
# Engine: 034d's collapsed E-weights (generic in p), 3D orbit lattice with
# weight pruning. All claims at the engine's established few-1e-3 grade.
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os, sys, functools
print = functools.partial(print, flush=True)
from scipy.special import sici
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
LOG2 = float(np.log(2.0)); LOG3 = float(np.log(3.0)); LOG5 = float(np.log(5.0))
GLN, GLW = np.polynomial.legendre.leggauss(12)

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

def Si(x):
    return sici(x)[0]

def Ew(p, m, wmax):
    out = []
    if m != 0:
        om = min(m, 0)
        out.append((-om-1, -float(p)**om))
        w0 = -om
    else:
        out.append((-1, 1.0/(p-1)))
        w0 = 0
    w = w0
    while w <= wmax:
        out.append((w, (1.0-1.0/p)*float(p)**(-w)))
        w += 1
    return out

WMAX = {2: 34, 3: 22, 5: 15}
ORB_PRUNE = 1e-8
RUNG_PRUNE = 1e-12

def _orbit_list(places):
    EXP_CAP = {2: 12, 3: 8, 5: 6}
    import itertools
    ranges = [range(-EXP_CAP[p], EXP_CAP[p]+1) for p in places]
    out = []
    for exps in itertools.product(*ranges):
        if np.prod([float(p)**(-abs(e)) for p, e in zip(places, exps)]) >= ORB_PRUNE:
            out.append(exps)
    return out

def _chunk_sum(exps_chunk, u, Lam, places):
    eu = np.exp(u); A = Lam*np.exp(-u)
    tot = np.zeros_like(u)
    for exps in exps_chunk:
        Q = np.prod([float(p)**e for p, e in zip(places, exps)])
        rungs = [(1.0, 1.0)]
        for p, e in zip(places, exps):
            new = []
            for (T0, W0) in rungs:
                for (w, ew) in Ew(p, e, WMAX[p]):
                    wt = W0*ew
                    if abs(wt) < RUNG_PRUNE and w > 2:
                        continue
                    new.append((T0*(float(p)**w), wt))
            rungs = new
        Ts = np.array([r[0] for r in rungs])
        Ws = np.array([r[1] for r in rungs])
        for sgn in (+1.0, -1.0):
            c = np.abs(Q - sgn*eu)
            small = c < 1e-13
            cs = np.where(small, 1.0, c)
            args = 2*np.pi*Lam*Ts[:, None]*(cs*A)[None, :]
            vals = Si(args)/cs[None, :]
            lim = 2*np.pi*Lam*Ts[:, None]*A[None, :]
            vals = np.where(small[None, :], lim, vals)
            tot += 2.0*(Ws @ vals)
    return tot

NCPU = 7
@parallel(ncpus=NCPU)
def _worker(exps_chunk, u_list, Lam, places):
    u = np.array(u_list)
    return list(_chunk_sum(exps_chunk, u, Lam, places))

def T_density(u, Lam, places):
    """S-local trace density — ORBIT-PARALLEL across NCPU cores."""
    orbits = _orbit_list(places)
    n_orb = len(orbits)
    chunks = [orbits[i::NCPU] for i in range(NCPU)]
    u_list = [float(v) for v in u]
    tot = np.zeros_like(u)
    for (_, ret) in _worker([(ch, u_list, float(Lam), tuple(places))
                             for ch in chunks if ch]):
        tot += np.array(ret)
    eu = np.exp(u)
    return eu*tot/np.pi, n_orb

def panels(lo, hi, base, centers, depth=33):
    pts = set([lo, hi])
    for bpt in np.arange(lo, hi+1e-12, base):
        pts.add(float(bpt))
    for c0 in centers:
        for i in range(1, depth+1):
            d = base*(0.5**i)
            for sgn in (+1, -1):
                pp = c0 + sgn*d
                if lo < pp < hi:
                    pts.add(float(pp))
            if d < 1e-10:
                break
    e = np.array(sorted(pts))
    mid = (e[1:]+e[:-1])/2; half = (e[1:]-e[:-1])/2
    keep = half > 1e-13
    un = (mid[keep][:, None] + half[keep][:, None]*GLN[None, :]).ravel()
    wn = (half[keep][:, None]*GLW[None, :]).ravel()
    return un, wn

print("034f: THE S-TOWER DILUTION — measuring along the gap's axis\n")

# ---------------- fixed probe pack (ELL = 0.52, 034c class) -----------------
c034 = json.load(open(os.path.join(OUT, "034c_bicutoff_trace.json")))
NUS = np.array([float(v) for v in c034["nus"]]); NP_ = len(NUS)
Zd = np.array(c034["Z"])
ELL = 0.52
NGr = 8001
yr = np.linspace(-ELL, ELL, NGr); dyr = yr[1]-yr[0]
wtr = np.full(NGr, dyr); wtr[0] = wtr[-1] = dyr/2
Hf = bump(yr/ELL)[None, :]*np.cos(np.outer(NUS, yr))
NFr = 1 << int(np.ceil(np.log2(2*NGr)))
ACf = irfft(np.abs(rfft(Hf, NFr))**2, NFr, axis=1)*dyr
lagr = np.arange(NGr)*dyr
CSf = [CubicSpline(lagr, ACf[i, :NGr]) for i in range(NP_)]
fh0 = Hf @ wtr; fh1 = (Hf*np.exp(yr)[None, :]) @ wtr
MBd = 2.0*fh0*fh1
F0f = np.array([float(CSf[i](0.0)) for i in range(NP_)])
band = (NUS >= 12.0) & (NUS <= 45.0)
Lam = 32.0
UN, WN = panels(-1.10, 1.10, 0.012,
                [0.0, LOG2, -LOG2, LOG3, -LOG3, np.log(1.5), -np.log(1.5)],
                depth=36)
auP = np.abs(UN); insP = auP <= 2*ELL - 1e-12
Xf = np.zeros((NP_, len(UN)))
for i in range(NP_):
    v = np.zeros(len(UN)); v[insP] = CSf[i](auP[insP]); Xf[i] = v

# ---------------- PART A: the dilution table --------------------------------
print("PART A — fixed probes (ELL=0.52, W-reach = {2} only), Lam = 32:")
print("   S          | orbits | N_S pred | -alpha   | kappa_S   | in-band rms | sub-band")
TOWERS = [((2,), 4.0), ((2, 3), 6.0), ((2, 3, 5), 7.5)]
rows = {}
for (places, NS) in TOWERS:
    T, n_orb = T_density(UN, Lam, places)
    paired = Xf @ (WN*T)
    Amat = np.vstack([Zd[band], F0f[band]]).T
    sol, _, _, _ = np.linalg.lstsq(Amat, paired[band], rcond=None)
    alpha = float(sol[0])
    core = MBd - paired/NS + 2.0*np.log(Lam)*F0f
    kappa = float(np.sum((Zd[band] - core[band])*F0f[band])/np.sum(F0f[band]**2))
    pred = core + kappa*F0f
    rms = float(np.sqrt(np.mean((pred[band] - Zd[band])**2)))
    sub = float(np.max(np.abs(pred[NUS <= 8.0] - Zd[NUS <= 8.0])))
    rows[str(places)] = {"NS": NS, "alpha": alpha, "kappa": kappa,
                         "rms": rms, "sub": sub}
    print("   %-10s | %6d | %8.2f | %8.4f | %+0.5f | %.3e   | %.3e"
          % (str(places), n_orb, NS, -alpha, kappa, rms, sub))
print("""   (counterterm fixed at N_S*2 ln(Lam) via slope/N_S = 2 — the 034c lock;
    places 3, 5 add NO Weil terms on this class: pure normalization + geometry.)""")

# ---------------- PART B: the third atom ------------------------------------
print("\nPART B — atom scan, S = {2,3,5}, Lam = 32 (probe-free):")
ATOMS = [("log 2", LOG2, "Lambda(2)"), ("log 3", LOG3, "Lambda(3)"),
         ("log 5", LOG5, "Lambda(5)"), ("log 6", LOG2+LOG3, "MIXED -> 0"),
         ("log(5/2)", LOG5-LOG2, "MIXED -> 0"), ("log 10", LOG2+LOG5, "MIXED -> 0"),
         ("log 15", LOG3+LOG5, "MIXED -> 0")]
NS5 = 7.5
atom = {}
for (name, c0, tag) in ATOMS:
    ua, wa = panels(c0-0.03, c0+0.03, 0.012, [c0], depth=36)
    Ta, _ = T_density(ua, Lam, (2, 3, 5))
    hw = 0.005
    m = np.abs(ua - c0) < hw
    mb = (np.abs(ua - c0) >= hw) & (np.abs(ua - c0) < 2*hw)
    mass = float(np.sum(wa[m]*Ta[m]))
    bsl = float(np.sum(wa[m])*np.sum(wa[mb]*Ta[mb])/max(np.sum(wa[mb]), 1e-300))
    atom[name] = mass - bsl
    print("   u = %-9s : atom = %+9.5f   [%s]" % (name, atom[name], tag))
print("   ratios: atom(log3)/atom(log2) = %.5f  (ln3/ln2 = %.5f)"
      % (atom["log 3"]/atom["log 2"], LOG3/LOG2))
print("           atom(log5)/atom(log2) = %.5f  (ln5/ln2 = %.5f)"
      % (atom["log 5"]/atom["log 2"], LOG5/LOG2))
print("           atom(log2)/N_S = %.5f  (log2 = %.5f)"
      % (atom["log 2"]/NS5, LOG2))

json.dump({"dilution": rows, "atoms": {k: float(v) for k, v in atom.items()}},
          open(os.path.join(OUT, "034f_s_tower_dilution.json"), "w"))
print("""
READING: the dilution table is the first measurement along the S-axis of
Connes Thm 5's limit — the axis where the open inch actually lives. If
(kappa_S, rms) stay S-stable while N_S walks the Mertens ladder, the
finite-S compressions converge uniformly on the class and the obstruction
is NOT in the prime tower (it concentrates at the archimedean place, as
Connes' function-field/number-field split predicts). If they grow with
N_S, the dilution is quantified — the gap has a measured rate. Part B
extends the von Mangoldt decode one prime deeper: three atoms at the
Lambda-weights, four mixed lags telescoped to zero — the Euler product
assembling with no fitted constants anywhere.""")
