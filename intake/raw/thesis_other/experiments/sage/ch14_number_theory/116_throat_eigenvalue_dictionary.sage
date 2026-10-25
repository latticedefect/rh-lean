#!/usr/bin/env sage
# =============================================================================
# 116 (SWING FOR IT — Hilbert-Polya at the throat?): 087b matched the COUNT
# N_sector(E)=N_zeros(2E) at lambda=sqrt2 (cumulative, 0.997). The sharp,
# bold question: does the self-adjoint throat operator W_out match the zeros
# EIGENVALUE-BY-EIGENVALUE — is 2 sqrt(-xi_n) = gamma_n for each individual n?
# If yes: the throat operator's SPECTRUM IS THE ZEROS = Hilbert-Polya realized
# at the throat = the assembled picture closing computationally. If only the
# count matches: it is the COUNTING operator (the smooth N(E)), not the zeros
# — also a real, honest finding (it pins exactly what the throat operator
# does). Let the data decide.
#
# THE OPERATOR (087b, verified): W_lambda = -d((lam^2-x^2)d) + (2pi lam)^2 x^2
# on the OUTSIDE problem |x|>lambda, even+odd parities, lambda=sqrt2 (the CM
# coincidence). Negative eigenvalues xi; energy E = sqrt(-xi); the dictionary
# N_sector(E)=N_zeros(2E) => the n-th combined eigenvalue predicts gamma_n =
# 2 sqrt(-xi_n).
#
# REGISTERED HYPOTHESES (the data picks):
#   (H-HP) eigenvalue-by-eigenvalue: 2 sqrt(-xi_n) = gamma_n to few % per n
#          => Hilbert-Polya at the throat (the spectrum IS the zeros). HUGE.
#   (H-count) the CUMULATIVE count matches (087b) but the individual
#          eigenvalues are a SMOOTH sequence (the prolate ladder), deviating
#          from the irregular gamma_n => the throat operator is the COUNTING
#          operator, not the zero operator. The honest expected branch.
#   READ: per-n |2 sqrt(-xi_n) - gamma_n|/gamma_n; if it stays few-% it's
#          HP; if it oscillates O(1) about 0 (smooth vs irregular) it's count.
# Tier: the operator/eigenvalues computation-grade (087b's verified
# construction); the verdict is whatever the per-n comparison shows — no
# prior forced.
# =============================================================================
import numpy as np, json, os, functools
print = functools.partial(print, flush=True)
from scipy.linalg import eigvalsh_tridiagonal
OUT = os.path.join(os.path.dirname(__file__), "_out")
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
print("="*72)
print("116: HILBERT-POLYA AT THE THROAT? — W_out eigenvalues vs the zeros,")
print("     EIGENVALUE-BY-EIGENVALUE (not just the count)")
print("="*72)

LAM = float(np.sqrt(2.0))

def build_mesh(lam, X, ppw, ximax):
    pts = [float(lam)]; x = float(lam)
    while x < X:
        x2 = x*x
        k2 = ((2*np.pi*lam)**2 * max(x2, lam*lam) + ximax)/max(x2 - lam*lam, 1e-12)
        k = np.sqrt(max(k2, (2*np.pi*lam)**2))
        dx = min(2*np.pi/(k*ppw), 0.02)
        x = x + dx; pts.append(min(x, X))
    return np.array(pts)

def spectrum_neg(lam, X, ppw, parity, ximax):
    xs = build_mesh(lam, X, ppw, ximax)
    xm = 0.5*(xs[1:] + xs[:-1]); n = len(xs); dxm = np.diff(xs)
    w = np.zeros(n); w[0] = dxm[0]/2; w[-1] = dxm[-1]/2
    w[1:-1] = 0.5*(dxm[:-1] + dxm[1:])
    kap = (xm*xm - lam*lam)/dxm
    diag = np.zeros(n); off = np.zeros(n-1)
    diag[:-1] += kap; diag[1:] += kap; off[:] = -kap
    q = (2*np.pi*lam)**2 * xs*xs; tg = 2*np.pi*lam
    if parity == 'even':
        gX = np.sin(tg*xs[-1])/xs[-1]
        gpX = tg*np.cos(tg*xs[-1])/xs[-1] - np.sin(tg*xs[-1])/xs[-1]**2
    else:
        gX = np.cos(tg*xs[-1])/xs[-1]
        gpX = -tg*np.sin(tg*xs[-1])/xs[-1] - np.cos(tg*xs[-1])/xs[-1]**2
    rob = (xs[-1]-xs[-2]) * gpX/gX if abs(gX) > 1e-3 else 0.0
    Ad = (-diag + q*w); Ad[-1] += -kap[-1]*rob; Ao = -off
    sw = 1.0/np.sqrt(w)
    d = Ad*sw*sw; e = Ao*sw[:-1]*sw[1:]
    return eigvalsh_tridiagonal(d, e, select='v', select_range=(-ximax, -1e-9))

# combined even+odd negative spectrum at lambda=sqrt2; E = sqrt(-xi)
EMAX = 40.0   # reach ~ first ~ zeros: gamma ~ 2E, E up to 40 -> gamma up to 80
X = 46.0; PPW = 28
print("\n[build] W_out at lambda=sqrt2, X=%.0f, ppw=%d; even+odd combined:" % (X, PPW))
ev = spectrum_neg(LAM, X, PPW, 'even', EMAX**2*1.05)
od = spectrum_neg(LAM, X, PPW, 'odd', EMAX**2*1.05)
xi = np.sort(np.concatenate([ev, od]))[::-1]    # least-negative first
E = np.sqrt(-xi)                                 # energies, ascending
E = np.sort(E)
gpred = 2.0*E                                    # the dictionary: gamma = 2E
print("   #eigenvalues (even %d + odd %d), E in [%.2f, %.2f]"
      % (len(ev), len(od), E[0], E[-1]))

print("\n[THE SHARP TEST] per-n: gamma_pred = 2 sqrt(-xi_n) vs the actual zero:")
print("   n    gamma_pred   gamma_actual   rel.dev    cumulative-count check")
N = min(15, len(gpred), len(ZS))
rels = []
for n in range(N):
    gp = gpred[n]; ga = ZS[n]
    rd = abs(gp-ga)/ga
    rels.append(rd)
    # cumulative: how many gpred <= ga vs n+1
    cc = int(np.sum(gpred <= ga))
    print("   %2d   %8.3f     %8.3f      %6.3f     N_pred(%.1f)=%d (actual %d)"
          % (n+1, gp, ga, rd, ga, cc, n+1))
med = float(np.median(rels))
# count-vs-eigenvalue discriminator: is the per-n dev small (HP) or O(1) osc?
osc = float(np.std([gpred[n]-ZS[n] for n in range(N)]))
print("\n   median per-n rel.dev = %.3f ; per-n (gpred-gamma) std = %.3f"
      % (med, osc))
# cumulative count at a few heights (the 087b check)
for Eh in [20, 40, 60]:
    npred = int(np.sum(gpred <= Eh)); nact = int(np.sum(ZS <= Eh))
    print("   cumulative N(gamma<=%d): pred %d, actual %d  (ratio %.3f)"
          % (Eh, npred, nact, npred/max(nact, 1)))

print("""
[READ THE DATA — no spin] If gamma_pred = 2 sqrt(-xi_n) tracks gamma_n
per-n at few-%, the throat operator's spectrum IS the zeros (Hilbert-
Polya at the throat). If the per-n deviation oscillates O(1) (a SMOOTH
prolate ladder vs the IRREGULAR zeros) while the CUMULATIVE count still
matches, the throat operator is the COUNTING operator (the smooth N(E)),
not the zero operator — 087b's count holds, HP does not. The verdict is
the table's, not a prior.""")

json.dump(dict(median_reldev=med, osc=osc,
               gpred=[float(x) for x in gpred[:N]],
               gactual=[float(x) for x in ZS[:N]]),
          open(os.path.join(OUT, "116_throat_dictionary.json"), "w"),
          indent=1, default=str)
print("[JSON -> _out/116_throat_dictionary.json]")
