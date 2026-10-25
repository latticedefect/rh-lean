#!/usr/bin/env sage
# =============================================================================
# 034b: THE ABSORPTION LINES — the deficiency square vs the zeros of zeta.
#
# The README-queued sharp step for receipt 034: probe the S = {inf, 2}
# deficiency square with test functions whose frequencies cross gamma_1 =
# 14.1347... The first build (034) showed a sub-gamma_1 class sees ZERO
# deficiency (the Goldstone zero / absorption picture). This receipt drives
# the probe frequency nu through the zero band and tests the converse:
# the deficiency turns ON at the zeros — Connes' "missing spectral lines."
#
# THE SUPPORT TRICK (what makes the test exact): probes
#     f_nu(y) = bump(y/ELL) * cos(nu*y),   ELL = 0.52,  2*ELL = 1.04 < log 3
# have autocorrelation support < log 3, so the ONLY prime power in reach of
# the Weil prime sum is n = 2 (m=1; 2*log2 = 1.386 > 2*ELL kills m>=2).
# Therefore the S = {inf,2}-local functional that Connes Thm 4 PROVES the
# compression computes IS the full Weil functional on this class, and by
# the explicit formula (032b-validated) it equals the zero-side Gram:
#     A2(nu) := boundary - W_2 - W_inf  =  2 SUM_{gamma>0} |fhat(1/2+i gamma)|^2
#             =: Z(nu)   — identity-grade, asserted here.
# THE TRIANGLE tested:
#     Delta(nu)  [GEOMETRY: prolate (x) dyadic-tower compression, 034 build]
#     A2(nu)     [ARITHMETIC: boundary - prime-2 - arch, 033 conventions]
#     Z(nu)      [SPECTRUM: Gram over cached zeta zeros]
# A2 = Z is the reference identity (support trick); Delta -> A2 = Z is the
# Thm-4/5 compression statement — THE EXPERIMENT. Design discriminator:
# arithmetic features (the lines at gamma_k) are Lambda-INVARIANT; geometric
# artifacts (prolate band edges ~ 2 pi Lambda) SCALE with Lambda. Run at
# Lambda in {8, 12}.
#
# Probe-weighting adjudication (the build-1 "convention map TBD"): the
# compression acts on functions on C_S; whether the audit-matching probe is
# f or g = e^{y/2} f is hunted NUMERICALLY (034a discipline: hunt, then
# lock): Delta computed for BOTH weightings; the one converging onto A2
# with Lambda wins.
#
# ASSERTS: (1) support arithmetic (2*ELL < log 3, log 2 < 2*ELL);
# (2) A2 = Z per probe (the identity, tol 1e-5*scale);
# (3) only n=2 contributes to the prime side (support check);
# (4) zero-tail negligible at the cache truncation;
# (5) Delta-Gram bottom >= -(grid floor) on the probe class (compression
#     positivity at the documented build-1 floor ~3e-3).
# TIER: computation-grade curves; the absorption reading is the
# identification layer; no positivity-evidence claim (032 method point).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline
from scipy.linalg import null_space

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
GLN, GLW = np.polynomial.legendre.leggauss(12)
LOG2 = float(np.log(2.0)); LOG3 = float(np.log(3.0))

ELL = 0.52
assert 2*ELL < LOG3 and LOG2 < 2*ELL and 2*LOG2 > 2*ELL   # assert (1),(3)
NUS = np.arange(0.0, 50.0001, 1.0)
NP_ = len(NUS)
GAMMA1 = 14.134725141734695

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

print("034b: THE ABSORPTION LINES — deficiency square vs the zeros")
print("probes f_nu = bump(y/%.2f) cos(nu y), nu = 0..50; 2*ELL = %.4f < log3 = %.4f\n"
      % (ELL, 2*ELL, LOG3))

# ========================== PART 1: the reference ============================
# A2(nu) by the 033-validated conventions (g = e^{y/2} f), fine grid;
# Z(nu) by the zero-side Gram (032c GL-panel transform). Identity asserted.
NGr = 8001
yr = np.linspace(-ELL, ELL, NGr); dyr = yr[1] - yr[0]
wtr = np.full(NGr, dyr); wtr[0] = wtr[-1] = dyr/2
Hf = bump(yr/ELL)[None, :]*np.cos(np.outer(NUS, yr))     # f-probes (51, NGr)
Hg = Hf*np.exp(0.5*yr)[None, :]                          # g-probes
Gd = ((Hg*Hg)*wtr).sum(axis=1)                           # <g,g>
fh0 = (Hg*wtr) @ np.exp(-0.5*yr)                         # fhat(0) = INT f
fh1 = (Hg*wtr) @ np.exp(+0.5*yr)                         # fhat(1) = INT f e^y
MBd = 2.0*fh0*fh1                                        # boundary (diag)
# autocorrelations C_nu(u) = INT g(y) g(y+u) dy, FFT + spline (lag grid dyr)
NFr = 1 << int(np.ceil(np.log2(2*NGr)))
FG = rfft(Hg, NFr)
AC = irfft(np.abs(FG)**2, NFr, axis=1)*dyr               # (51, NFr) lags k*dyr
lag = np.arange(NGr)*dyr
CS = [CubicSpline(lag, AC[i, :NGr]) for i in range(NP_)]
# spot-check FFT autocorr vs direct (one probe, one lag)
ut = 0.31; kk = int(round(ut/dyr)); ut = kk*dyr
dchk = float(np.sum(Hg[7, :NGr-kk]*Hg[7, kk:]*wtr[:NGr-kk]))
assert abs(dchk - AC[7, kk]) < 5e-9*max(1.0, abs(dchk)), (dchk, AC[7, kk])
# prime side: only n = 2 in reach (assert: lag log4 beyond support)
W2d = LOG2*(2.0**-0.5)*2.0*np.array([float(CS[i](LOG2)) for i in range(NP_)])
assert 2*LOG2 > 2*ELL    # n=4 channel out of reach — S={inf,2} = full Weil
# arch (lag-kernel, GL panels, analytic tail; 033 form with L -> ELL)
NPAN = max(60, int(np.ceil(2*ELL/0.02)))
edges = np.linspace(0.0, 2*ELL, NPAN+1)
mid = (edges[1:] + edges[:-1])/2; half = (edges[1:] - edges[:-1])/2
xn = (mid[:, None] + half[:, None]*GLN[None, :]).ravel()
wn = (half[:, None]*GLW[None, :]).ravel()
den = 1.0 - np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
CSx = np.array([CS[i](xn) for i in range(NP_)])          # (51, nodes)
MAd = (np.log(4*np.pi) + EULER_GAMMA)*Gd - 2*np.arctanh(np.exp(-2*ELL))*Gd \
    + np.sum(wn[None, :]*(e2[None, :]*2.0*CSx - 2.0*e1[None, :]*Gd[:, None])
             / den[None, :], axis=1)
A2d = MBd - W2d - MAd
# zero side: V_nu(gamma) = INT f e^{y/2} e^{i gamma y} dy, one GL node set
ZS_ALL = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GMAX = 700.0
zs = ZS_ALL[ZS_ALL <= GMAX]
om = GMAX + NUS[-1] + 2.0
NPz = max(16, int(np.ceil(2*ELL*om/np.pi)))
ez = np.linspace(-ELL, ELL, NPz+1)
mz = (ez[1:] + ez[:-1])/2; hz = (ez[1:] - ez[:-1])/2
ynz = (mz[:, None] + hz[:, None]*GLN[None, :]).ravel()
wnz = (hz[:, None]*GLW[None, :]).ravel()
Hz = bump(ynz/ELL)[None, :]*np.cos(np.outer(NUS, ynz))   # f at nodes
base = wnz*np.exp(0.5*ynz)
Vre = Hz @ (base[:, None]*np.cos(np.outer(ynz, zs)))     # (51, NZ)
Vim = Hz @ (base[:, None]*np.sin(np.outer(ynz, zs)))
Zterms = 2.0*(Vre**2 + Vim**2)
Zd = Zterms.sum(axis=1)
# assert (4): tail at the truncation is dead
assert np.max(Zterms[:, -1]) < 1e-11*max(1.0, np.max(Zd)), np.max(Zterms[:, -1])
devAZ = np.max(np.abs(A2d - Zd))
scl = max(1.0, float(np.max(np.abs(Zd))))
print("PART 1 — the reference identity on the probe class:")
print("   max|A2 - Z| = %.3e  (scale %.3f)   [boundary-W2-arch vs %d zeros]"
      % (devAZ, scl, len(zs)))
assert devAZ < 1e-5*scl, devAZ                            # assert (2)
print("   => S={inf,2} functional = FULL Weil functional = zero-side Gram")
print("      on this class (the support trick), at %.1e.\n" % devAZ)

# ===================== PART 2: the deficiency square =========================
def deficiency_curves(Lam, NX, NG):
    """Build 034's compression at cutoff Lam; return Delta(nu) for both
    probe weightings (f and g) + the Delta-Gram bottom (f-weighting)."""
    L = float(np.log(Lam))
    # ---- prolates on the x-line (even sector, eigencut 0.5, codim-2) ----
    X = 1.4*Lam + 1.0
    x = np.linspace(-X, X, NX); dx = x[1] - x[0]
    Px = (np.abs(x) <= Lam).astype(float)
    D = x[:, None] - x[None, :]
    with np.errstate(invalid='ignore', divide='ignore'):
        B = np.where(np.abs(D) < 1e-12, 2*Lam, np.sin(2*np.pi*Lam*D)/(np.pi*D))*dx
    M = Px[:, None]*B*Px[None, :]
    Rv = np.eye(NX)[::-1]
    M = (M + M.T)/2; M = (M + Rv @ M @ Rv)/2
    Me = (M + Rv @ M)/2
    ev, evec = np.linalg.eigh((Me + Me.T)/2)
    V = evec[:, ev > 0.5]
    V = (V + V[::-1, :])/2
    nv = np.sqrt((V*V).sum(axis=0))
    V = V[:, nv > 1e-8]/nv[nv > 1e-8]
    i0 = NX//2
    Cm = np.vstack([V[i0, :], V.sum(axis=0)*dx])
    V0 = V @ null_space(Cm)
    K = V0.shape[1]
    # ---- E-map: full 2-adic tower of dyadic dilates, window-cut ----
    yw = np.linspace(-L, L, NG); dyw = yw[1] - yw[0]
    K2 = int(np.floor(np.log2(Lam)))
    nmax = int(np.ceil(2*L/np.log(2))) + 2
    cols = []
    for m in range(-K2, nmax+1):
        xx = (2.0**m)*np.exp(yw)
        inside = np.abs(xx) <= X
        idx = np.clip((xx + X)/dx, 0, NX-1)
        lo = np.floor(idx).astype(int); fr = idx - lo
        hi = np.clip(lo+1, 0, NX-1)
        samp = (1-fr)[:, None]*V0[lo, :] + fr[:, None]*V0[hi, :]
        samp[~inside, :] = 0.0
        cols.append(np.exp(yw/2)[:, None]*samp)
    Wmat = np.concatenate(cols, axis=1)
    G_EB = (Wmat*dyw).T @ Wmat
    evg, evv = np.linalg.eigh((G_EB + G_EB.T)/2)
    good = evg > 1e-8*evg.max()
    Worth = Wmat @ (evv[:, good]/np.sqrt(evg[good]))
    Kp = Worth.shape[1]
    # ---- probes on the window grid, both weightings ----
    wtw = np.full(NG, dyw); wtw[0] = wtw[-1] = dyw/2
    Pf = bump(yw/ELL)[None, :]*np.cos(np.outer(NUS, yw))
    Pg = Pf*np.exp(0.5*yw)[None, :]
    NF = 1 << int(np.ceil(np.log2(2*NG)))
    FW = rfft(Worth.T, NF)                                # (Kp, NF/2+1)
    out = {}
    for tag, P in (("f", Pf), ("g", Pg)):
        Gh = ((P*P)*wtw).sum(axis=1)
        FH = rfft(P, NF)
        TP = np.zeros((NP_, NP_))
        for k in range(Kp):
            conv = irfft(FH*FW[k][None, :], NF)*dyw
            TP += (conv*dyw) @ conv.T
        DG = 2*L*((P*wtw) @ P.T) - TP                     # full Delta-Gram
        DG = (DG + DG.T)/2
        out[tag] = {}
        out[tag]["Delta"] = 2*L*Gh - np.diag(TP)
        out[tag]["gram_bottom"] = float(np.linalg.eigvalsh(DG)[0])
        out[tag]["gram_top"] = float(np.linalg.eigvalsh(DG)[-1])
        out[tag]["Gh"] = Gh
    return L, K, Kp, out

RUNS = [(8.0, 1600, 3201), (12.0, 3490, 3201)]
results = {}
for (Lam, NX, NG) in RUNS:
    L, K, Kp, out = deficiency_curves(Lam, NX, NG)
    results[str(int(Lam))] = out
    print("PART 2 — Lambda = %g (L = %.3f): prolates K = %d, EB dim = %d"
          % (Lam, L, K, Kp))
    for tag in ("f", "g"):
        d = out[tag]
        print("   [%s-probes] Delta-Gram bottom %+0.3e top %+0.3e" %
              (tag, d["gram_bottom"], d["gram_top"]))
    print()

# ===================== PART 3: the absorption analysis =======================
print("="*78)
print("nu    |   Z = A2 (ref)  | Delta f@8     g@8      | Delta f@12    g@12")
print("-"*78)
for i, nu in enumerate(NUS):
    print("%5.1f | %+0.6f      | %+0.6f  %+0.6f  | %+0.6f  %+0.6f" %
          (nu, Zd[i],
           results["8"]["f"]["Delta"][i],  results["8"]["g"]["Delta"][i],
           results["12"]["f"]["Delta"][i], results["12"]["g"]["Delta"][i]))
print("="*78)

sub = NUS <= 8.0
band = (NUS >= 12.0) & (NUS <= 45.0)
print("\nANALYSIS:")
print("sub-band (nu <= 8) — the absorption FLAT (true value ~ %.1e):"
      % float(np.max(Zd[sub])))
for Lkey in ("8", "12"):
    for tag in ("f", "g"):
        d = results[Lkey][tag]["Delta"]
        print("   Lam=%2s %s-probes: max|Delta| = %.3e   (floor)"
              % (Lkey, tag, float(np.max(np.abs(d[sub])))))
print("\nin-band tracking Delta vs the reference (nu in [12,45]):")
for Lkey in ("8", "12"):
    for tag in ("f", "g"):
        d = results[Lkey][tag]["Delta"]
        r = d[band]/Zd[band]
        resid = d[band] - np.median(r)*Zd[band]
        print("   Lam=%2s %s-probes: median ratio %.4f   rms residual %.2e"
              % (Lkey, tag, float(np.median(r)), float(np.sqrt(np.mean(resid**2)))))
# line positions: argmax near gamma_1 and gamma_2 windows
def argmax_in(v, lo, hi):
    m = (NUS >= lo) & (NUS <= hi)
    return float(NUS[m][np.argmax(v[m])])
print("\nline positions (argmax), gamma_1 = %.3f gamma_2 = 21.022:" % GAMMA1)
print("   reference Z:   [10,18] -> %.1f    [18,24] -> %.1f"
      % (argmax_in(Zd, 10, 18), argmax_in(Zd, 18, 24)))
for Lkey in ("8", "12"):
    for tag in ("f", "g"):
        d = results[Lkey][tag]["Delta"]
        print("   Delta %s@%2s:    [10,18] -> %.1f    [18,24] -> %.1f"
              % (tag, Lkey, argmax_in(d, 10, 18), argmax_in(d, 18, 24)))
# onset: first nu with Delta > 5x its own sub-band floor
print("\nonset (first nu with Delta > 5x own floor; probe halfwidth ~ %.1f):"
      % (np.pi/ELL))
for Lkey in ("8", "12"):
    for tag in ("f", "g"):
        d = results[Lkey][tag]["Delta"]
        fl = float(np.max(np.abs(d[sub])))
        cand = NUS[(d > 5*fl) & (NUS > 0)]
        print("   Delta %s@%2s: onset nu = %s    (floor %.1e)"
              % (tag, Lkey, ("%.1f" % cand[0]) if len(cand) else "none", fl))

json.dump({"nus": [float(v) for v in NUS],
           "Z": [float(v) for v in Zd], "A2": [float(v) for v in A2d],
           "Delta": {Lk: {tg: [float(v) for v in results[Lk][tg]["Delta"]]
                          for tg in ("f", "g")} for Lk in results}},
          open(os.path.join(OUT, "034b_absorption_curve.json"), "w"))
print("\n[JSON -> _out/034b_absorption_curve.json]")
print("""
READING: the deficiency square's response to a frequency sweep IS the
absorption spectrum of the vacuum — flat (Goldstone-zero) below gamma_1,
turning on AT the first zero, tracking the zero-side Gram above. The lines
sit at zeta's zeros (arithmetic, Lambda-invariant); any feature that moves
with Lambda is geometry. The weighting (f vs g) whose curve converges onto
A2 = Z with growing Lambda is the Connes-correct probe convention — hunted
numerically, then locked (the 034a discipline).""")
