#!/usr/bin/env sage
# =============================================================================
# 035: THE DSS ECHOING-PERIOD CONSTRAINT (Ecker-Ecker-Grumiller PRL 136,
# 191401 (2026)) vs THE FLIP LATTICE.
#
# EEG: critical-collapse vacua at large D are spacetime crystals, DSS lattice
# t -> e^{-Delta} t (module group e^{Delta Z} — the function-field-ization
# gravity performs; Connes' trace formula closes exactly for module q^Z).
# Their NLO viability constraint (20), stated in the text: at every zero
# tau_0 of beta,   beta''(tau_0) + 3 beta'(tau_0) = 0   (simple zero there).
# 2-mode odd-harmonic ansatz (their eq 21, generalized to period Delta):
#     beta(tau) = cos(2 pi tau/Delta) + (1/A) sin(6 pi tau/Delta),
# which obeys beta(tau+Delta/2) = -beta(tau) automatically (asserted).
#
# With u = (2 pi/Delta) tau and the zero condition (1/A)sin 3u0 = -cos u0,
# the constraint reduces to (derivation in comments below):
#     g(u0; w) = 8 w cos u0 - 3 sin u0 - 9 cos u0 cot 3u0 = 0,  w = 2 pi/Delta,
#     A = -sin 3u0 / cos u0.
# QUESTIONS: the curve A(Delta); its branches/bifurcations; values at the
# framework periods Delta = log q (q = 2, 3, 5, 7) and their Delta = 1;
# whether anything distinguished lands on a flip period. Identification-
# grade exploration; no promotion. (LO profiles (7)-(13) live in omitted
# images + their notebook; out of scope here — header-noted.)
#
# ASSERTS: antisymmetry exact; each accepted root satisfies the tau-space
# constraint to 1e-9; single zero of beta in [0, Delta/2); simplicity.
# =============================================================================
import numpy as np
from scipy.optimize import brentq

# derivation: beta = cos u + (1/A) sin 3u,  d/dtau = w d/du
#  beta'  = w(-sin u + (3/A) cos 3u)
#  beta'' = w^2(-cos u - (9/A) sin 3u)
#  at a zero: (1/A) sin 3u0 = -cos u0  =>  beta''(tau0) = w^2(8 cos u0)
#  constraint: w^2 8 cos u0 + 3w(-sin u0 + (3/A)cos 3u0) = 0; divide by w,
#  insert 1/A = -cos u0/sin 3u0:
def g_of_u(u, w):
    return 8.0*w*np.cos(u) - 3.0*np.sin(u) - 9.0*np.cos(u)/np.tan(3.0*u)

def beta_funcs(A, w):
    b   = lambda t: np.cos(w*t) + (1.0/A)*np.sin(3.0*w*t)
    bp  = lambda t: w*(-np.sin(w*t) + (3.0/A)*np.cos(3.0*w*t))
    bpp = lambda t: w*w*(-np.cos(w*t) - (9.0/A)*np.sin(3.0*w*t))
    bppp= lambda t: w**3*(np.sin(w*t) - (27.0/A)*np.cos(3.0*w*t))
    return b, bp, bpp, bppp

def solve_branches(Delta):
    """All admissible (u0, A) for the 2-mode ansatz at period Delta."""
    w = 2*np.pi/Delta
    # singularities of cot(3u) in (0, pi): u = pi/3, 2pi/3; scan between
    pts = np.linspace(1e-4, np.pi-1e-4, 4001)
    bad = (np.abs(np.sin(3*pts)) < 5e-3) | (np.abs(np.cos(pts)) < 5e-3)
    out = []
    gv = np.where(bad, np.nan, g_of_u(pts, w))
    for i in range(len(pts)-1):
        if np.isnan(gv[i]) or np.isnan(gv[i+1]) or gv[i]*gv[i+1] > 0:
            continue
        u0 = brentq(lambda u: g_of_u(u, w), pts[i], pts[i+1], xtol=1e-14)
        A = -np.sin(3*u0)/np.cos(u0)
        if not np.isfinite(A) or abs(A) < 1e-8: continue
        b, bp, bpp, bppp = beta_funcs(A, w)
        t0 = u0/w
        # tau-space constraint check (independent of the algebra above)
        assert abs(b(t0)) < 1e-10, (Delta, u0)
        assert abs(bpp(t0) + 3*bp(t0)) < 1e-8*max(1.0, w*w), (Delta, u0)
        # antisymmetry beta(t+D/2) = -beta(t) (exact for odd harmonics)
        ts = np.linspace(0, Delta, 101)
        assert np.max(np.abs(b(ts+Delta/2) + b(ts))) < 1e-12
        # single zero of beta in [0, Delta/2)?
        th = np.linspace(0, Delta/2, 20001, endpoint=False)
        bv = b(th)
        nz = int(np.sum(bv[:-1]*bv[1:] < 0))
        # simplicity of the zero of beta''+3beta' at tau0
        simple = abs(bppp(t0) + 3*bpp(t0)) > 1e-8*w**3
        out.append((u0, A, nz, simple))
    return out

print("EEG NLO constraint, 2-mode ansatz: admissible A(Delta) branches")
print("(admissible = single zero in half-period AND simple constraint zero)\n")
FRAME = [("log 2", float(np.log(2))), ("log 3", float(np.log(3))),
         ("EEG example", 1.0), ("log 5", float(np.log(5))),
         ("log 7", float(np.log(7)))]
for name, D in FRAME:
    rows = solve_branches(D)
    adm = [(u, A) for (u, A, nz, s) in rows if nz == 1 and s]
    print("Delta = %-12s = %.6f :" % (name, D))
    for (u, A, nz, s) in rows:
        tag = "ADMISSIBLE" if (nz == 1 and s) else ("multi-zero" if nz != 1 else "degenerate")
        print("   u0/pi = %.6f   A = %+10.6f   1/A = %+9.6f   [%s]"
              % (u/np.pi, A, 1.0/A, tag))
    print()

# ---------------------------------------------------------- the A(Delta) scan
print("scan: admissible branches over Delta in (0.08, 3.2]")
Ds = np.arange(0.08, 3.2001, 0.004)
branch = {}
for D in Ds:
    for (u, A, nz, s) in solve_branches(D):
        if nz == 1 and s:
            key = round(u/np.pi, 1)        # crude branch label by u0 location
            branch.setdefault(key, []).append((D, u, A))
print("branches found (label = u0/pi rounded to 0.1): %s" %
      sorted(branch.keys()))
for key in sorted(branch.keys()):
    arr = np.array([(d, a) for (d, _, a) in branch[key]])
    d, a = arr[:, 0], arr[:, 1]
    print("\nbranch u0/pi ~ %.1f : Delta range [%.3f, %.3f], A range [%.4f, %.4f]"
          % (key, d.min(), d.max(), a.min(), a.max()))
    # interior extrema of A(Delta) on the branch
    da = np.gradient(a, d)
    sgn = np.sign(da)
    for i in range(1, len(d)-1):
        if sgn[i-1]*sgn[i] < 0:
            print("   interior extremum of A at Delta = %.4f  (A = %.6f)"
                  % (d[i], a[i]))
    # branch endpoints (bifurcations) — where the branch appears/disappears
    print("   endpoints: Delta = %.4f (A=%.4f) and Delta = %.4f (A=%.4f)"
          % (d[0], a[0], d[-1], a[-1]))
    # framework-period values on this branch, interpolated
    for name, D0 in FRAME:
        if d.min() <= D0 <= d.max():
            A0 = float(np.interp(D0, d, a))
            print("   A(%s = %.4f) = %.6f   1/A = %.6f" % (name, D0, A0, 1.0/A0))

print("""
READING (identification tier): the constraint defines smooth branches
A(Delta) — at NLO the period is NOT yet unique (consistent with EEG: higher
orders must add constraints). The receipt records where the branches live,
their bifurcation endpoints and extrema, and the forced amplitudes at the
flip periods log q vs EEG's Delta = 1. Distinguished-point coincidences
with framework numbers are to be read as FLAGS for the higher-order
(NNLO+) constraint computation, not results.""")
