#!/usr/bin/env sage
# =============================================================================
# 034g: THE CAP-STABILITY PASS — settling 034f's -28% flag.
#
# 034f's {2,3,5} dilution row decoded -alpha = 5.425 vs the predicted
# N_S = 7.5 (-28%, non-monotone vs the {2}/{2,3} rows at -0.2%/+2.3%).
# FLAGGED as likely cap truncation: the orbit lattice was cut at
# EXP_CAP[5] = 6 and ORB_PRUNE = 1e-8 — the 5-adic ladder is the
# shallowest, and each pruned orbit removes mass from the smooth
# (normalization-carrying) part of the density.  REQUIRED before any
# dilution-RATE claim (README receipt 034f block).
#
# DESIGN: the {2,3,5} row + the prime/mixed atoms, at THREE cap configs:
#   cfg0 (baseline)  EXP_CAP={2:12,3:8,5:6},  ORB_PRUNE=1e-8   (034f replicate)
#   cfg1 (deep)      EXP_CAP={2:13,3:9,5:8},  ORB_PRUNE=1e-9
#   cfg2 (stress)    EXP_CAP={2:14,3:10,5:9}, ORB_PRUNE=1e-10
# Verdict rule, registered before the run: if -alpha walks monotonically
# toward 7.5 as the caps deepen, the flag was truncation (and the walk's
# limit is the dilution data point); if -alpha is cap-stable at ~5.4, the
# deficit is real and the N_S = 2*prod(1-1/p)^{-1} prediction itself is
# wrong at three places on this class.
#
# Multicore discipline (M3 Pro, the standing rules): NCPU = 11 (5P+6E),
# chunk factor 3 for P/E load balancing, all prints flushed, JSON written
# after EVERY config (crash-safe) with default=float (the 034f
# RealLiteral bug, fixed).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os, sys, functools, itertools, time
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
RUNG_PRUNE = 1e-12
NCPU = 11
CHUNKF = 3          # 33 chunks over 11 workers — P/E load balancing

def _orbit_list(places, exp_cap, orb_prune):
    ranges = [range(-exp_cap[p], exp_cap[p]+1) for p in places]
    out = []
    for exps in itertools.product(*ranges):
        if np.prod([float(p)**(-abs(e)) for p, e in zip(places, exps)]) >= orb_prune:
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

@parallel(ncpus=NCPU)
def _worker(exps_chunk, u_list, Lam, places):
    u = np.array(u_list)
    return list(_chunk_sum(exps_chunk, u, Lam, places))

def T_density(u, Lam, places, exp_cap, orb_prune):
    orbits = _orbit_list(places, exp_cap, orb_prune)
    n_orb = len(orbits)
    nch = NCPU*CHUNKF
    chunks = [orbits[i::nch] for i in range(nch)]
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

print("034g: CAP-STABILITY PASS — the {2,3,5} dilution row vs orbit caps")
print("NCPU = %d, chunk factor %d\n" % (NCPU, CHUNKF))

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

PLACES = (2, 3, 5)
NS5 = 7.5
CONFIGS = [
    ("cfg0 (034f baseline)", {2: 12, 3: 8, 5: 6}, 1e-8),
    ("cfg1 (deep)",          {2: 13, 3: 9, 5: 8}, 1e-9),
    ("cfg2 (stress)",        {2: 14, 3: 10, 5: 9}, 1e-10),
]
ATOMS = [("log 2", LOG2, "Lambda(2)"), ("log 3", LOG3, "Lambda(3)"),
         ("log 5", LOG5, "Lambda(5)"), ("log 6", LOG2+LOG3, "MIXED -> 0")]

results = {}
for (tag, cap, prune) in CONFIGS:
    t0 = time.time()
    print("="*74)
    print("%s : EXP_CAP=%s ORB_PRUNE=%.0e" % (tag, cap, prune))
    # ---- dilution row -------------------------------------------------
    T, n_orb = T_density(UN, Lam, PLACES, cap, prune)
    paired = Xf @ (WN*T)
    Amat = np.vstack([Zd[band], F0f[band]]).T
    sol, _, _, _ = np.linalg.lstsq(Amat, paired[band], rcond=None)
    alpha = float(sol[0])
    core = MBd - paired/NS5 + 2.0*np.log(Lam)*F0f
    kappa = float(np.sum((Zd[band] - core[band])*F0f[band])/np.sum(F0f[band]**2))
    pred = core + kappa*F0f
    rms = float(np.sqrt(np.mean((pred[band] - Zd[band])**2)))
    sub = float(np.max(np.abs(pred[NUS <= 8.0] - Zd[NUS <= 8.0])))
    print("   orbits = %d   -alpha = %.4f (pred %.2f)   kappa = %+.5f" %
          (n_orb, -alpha, NS5, kappa))
    print("   in-band rms = %.3e   sub-band = %.3e   [row time %.0fs]" %
          (rms, sub, time.time()-t0))
    # ---- atoms ---------------------------------------------------------
    atom = {}
    for (name, c0, lbl) in ATOMS:
        ua, wa = panels(c0-0.03, c0+0.03, 0.012, [c0], depth=36)
        Ta, _ = T_density(ua, Lam, PLACES, cap, prune)
        hw = 0.005
        m = np.abs(ua - c0) < hw
        mb = (np.abs(ua - c0) >= hw) & (np.abs(ua - c0) < 2*hw)
        mass = float(np.sum(wa[m]*Ta[m]))
        bsl = float(np.sum(wa[m])*np.sum(wa[mb]*Ta[mb])/max(np.sum(wa[mb]), 1e-300))
        atom[name] = mass - bsl
        print("   atom(%-7s) = %+9.5f   [%s]" % (name, atom[name], lbl))
    print("   atom(log3)/atom(log2) = %.5f  (ln3/ln2 = %.5f)"
          % (atom["log 3"]/atom["log 2"], LOG3/LOG2))
    print("   atom(log5)/atom(log2) = %.5f  (ln5/ln2 = %.5f)"
          % (atom["log 5"]/atom["log 2"], LOG5/LOG2))
    print("   atom(log2)/N_S = %.5f  (log2 = %.5f)   [config time %.0fs]"
          % (atom["log 2"]/NS5, LOG2, time.time()-t0))
    results[tag] = {"cap": {str(k): int(v) for k, v in cap.items()},
                    "prune": prune, "orbits": n_orb, "alpha": alpha,
                    "kappa": kappa, "rms": rms, "sub": sub, "atoms": atom}
    # crash-safe dump after every config, floats forced
    json.dump(results, open(os.path.join(OUT, "034g_cap_stability.json"), "w"),
              default=float, indent=1)

print("="*74)
print("VERDICT TABLE (-alpha vs caps; registered rule in header):")
for (tag, _, _) in CONFIGS:
    if tag in results:
        r = results[tag]
        print("   %-22s orbits %6d   -alpha = %.4f   rms %.3e" %
              (tag, r["orbits"], -r["alpha"], r["rms"]))
print("done.")
