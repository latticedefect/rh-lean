#!/usr/bin/env sage
# =============================================================================
# 034h: THE LAMBDA SCAN — the {2,3,5} band deficit vs the telescope.
#
# 034g settled the cap question: the -28% band decode (-alpha = 5.4246 vs
# N_S = 7.5) is CAP-STABLE to four decimals (cfg0 4433 orbits @1e-8 ==
# cfg1 6525 orbits @1e-9). NOT truncation. And 034g's atoms split from the
# band: atom(log2) decodes N_S = 7.42 (-1.1%, the Euler product CORRECT at
# the prime lags) while the in-band affine decode reads 5.42. The deficit
# is in the SMOOTH/band part only.
#
# HYPOTHESIS (registered): at three places the composite lags become DENSE
# near zero (log 5/4 = 0.223, log 6/5 = 0.182, log 9/8 = 0.118, log 10/9,
# log 16/15, log 25/24 ...) — all inside the ELL = 0.52 probe correlation
# support. Their unit-orbit telescope cancels only as Lambda -> inf (the
# 034d/e pattern: mixed atoms die ~octave per octave). At Lambda = 32 the
# un-cancelled composite mass pollutes the in-band pairing and the affine
# fit redistributes it, dragging alpha. PREDICTION: -alpha walks toward
# 7.5 as Lambda grows, and the small mixed atoms shrink ~octave per
# octave. ALTERNATIVE: -alpha Lambda-stable at ~5.4 => the N_S
# normalization model itself is wrong at three places on this class (a
# real structural finding about the S-tower).
#
# DESIGN: the {2,3,5} dilution row at Lambda in {32 (rail), 48, 64};
# the {2,3} control row at Lambda = 64 (the 2-place decode must stay ~6.0
# — guards against a Lambda-dependent fit artifact); the atom set at
# Lambda = 64 including the SMALL mixed lags log(5/4), log(6/5), log(9/8)
# (the hypothesized polluters, measured directly). Caps = cfg0 (verified
# sufficient by 034g). Multicore standing rules: NCPU = 11, chunk factor
# 3, flushed prints, crash-safe JSON with default=float.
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
EXP_CAP = {2: 12, 3: 8, 5: 6}      # cfg0 — verified sufficient (034g)
ORB_PRUNE = 1e-8
RUNG_PRUNE = 1e-12
NCPU = 11
CHUNKF = 3

def _orbit_list(places):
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

@parallel(ncpus=NCPU)
def _worker(exps_chunk, u_list, Lam, places):
    u = np.array(u_list)
    return list(_chunk_sum(exps_chunk, u, Lam, places))

def T_density(u, Lam, places):
    orbits = _orbit_list(places)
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

print("034h: THE LAMBDA SCAN — band deficit vs the mixed-orbit telescope")
print("caps = cfg0 (034g-verified), NCPU = %d\n" % NCPU)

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
UN, WN = panels(-1.10, 1.10, 0.012,
                [0.0, LOG2, -LOG2, LOG3, -LOG3, np.log(1.5), -np.log(1.5)],
                depth=36)
auP = np.abs(UN); insP = auP <= 2*ELL - 1e-12
Xf = np.zeros((NP_, len(UN)))
for i in range(NP_):
    v = np.zeros(len(UN)); v[insP] = CSf[i](auP[insP]); Xf[i] = v

def dilution_row(places, NS, Lam):
    t0 = time.time()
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
    print("   S=%-9s Lam=%2d | orbits %5d | -alpha = %.4f (pred %.2f) | "
          "kappa %+.5f | rms %.3e | sub %.3e | %ds" %
          (str(places), Lam, n_orb, -alpha, NS, kappa, rms, sub,
           int(time.time()-t0)))
    return {"orbits": n_orb, "alpha": alpha, "kappa": kappa,
            "rms": rms, "sub": sub}

ATOMS = [("log 2", LOG2, "Lambda(2)"), ("log 3", LOG3, "Lambda(3)"),
         ("log 5", LOG5, "Lambda(5)"), ("log 6", LOG2+LOG3, "MIXED -> 0"),
         ("log(9/8)", 2*LOG3-3*LOG2, "MIXED small -> 0"),
         ("log(6/5)", LOG2+LOG3-LOG5, "MIXED small -> 0"),
         ("log(5/4)", LOG5-2*LOG2, "MIXED small -> 0")]

def atom_scan(places, Lam, NS):
    atom = {}
    for (name, c0, lbl) in ATOMS:
        ua, wa = panels(c0-0.03, c0+0.03, 0.012, [c0], depth=36)
        Ta, _ = T_density(ua, Lam, places)
        hw = 0.005
        m = np.abs(ua - c0) < hw
        mb = (np.abs(ua - c0) >= hw) & (np.abs(ua - c0) < 2*hw)
        mass = float(np.sum(wa[m]*Ta[m]))
        bsl = float(np.sum(wa[m])*np.sum(wa[mb]*Ta[mb])/max(np.sum(wa[mb]), 1e-300))
        atom[name] = mass - bsl
        print("   atom(%-8s) = %+9.5f   [%s]" % (name, atom[name], lbl))
    print("   atom(log3)/atom(log2) = %.5f  (ln3/ln2 = %.5f)"
          % (atom["log 3"]/atom["log 2"], LOG3/LOG2))
    print("   atom(log2)-implied N_S = %.4f  (pred %.2f)"
          % (atom["log 2"]/LOG2, NS))
    return atom

results = {"rows": {}, "atoms": {}}
PL5 = (2, 3, 5); PL3 = (2, 3)

print("THE ROWS (band decode vs Lambda; registered prediction in header):")
for Lam in [32, 48, 64]:
    results["rows"]["S235_Lam%d" % Lam] = dilution_row(PL5, 7.5, Lam)
    json.dump(results, open(os.path.join(OUT, "034h_lambda_scan.json"), "w"),
              default=float, indent=1)
print("CONTROL ({2,3} at Lam=64 — must stay ~6.0):")
results["rows"]["S23_Lam64"] = dilution_row(PL3, 6.0, 64)
json.dump(results, open(os.path.join(OUT, "034h_lambda_scan.json"), "w"),
          default=float, indent=1)

print("\nATOMS at S={2,3,5}, Lam=64 (prime + the small-mixed polluters):")
results["atoms"]["S235_Lam64"] = atom_scan(PL5, 64, 7.5)
json.dump(results, open(os.path.join(OUT, "034h_lambda_scan.json"), "w"),
          default=float, indent=1)

print("\nVERDICT TABLE:")
for k in ["S235_Lam32", "S235_Lam48", "S235_Lam64"]:
    r = results["rows"][k]
    print("   %-12s -alpha = %.4f   rms %.3e" % (k, -r["alpha"], r["rms"]))
print("""
READING RULE (registered in header): -alpha walking toward 7.5 with
Lambda + shrinking small-mixed atoms => the band deficit is the finite-
Lambda mixed-orbit telescope (the o(1) of Connes Thm 4, measured at
three places — the dilution's mechanism named). Lambda-stable at ~5.4 =>
the N_S model is wrong at three places on this class (structural).""")
print("done.")
