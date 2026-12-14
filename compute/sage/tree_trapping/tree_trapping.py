# tree_trapping (2026-12-14). Tom: "Yes, build them".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_tree_trapping/RUN.md):
#   QUESTION: On the radial sector of the (q + 1)-regular tree with a defect V at the root, truncated at depth n and
#   written in the Jacobi form of RH.TreeTrapping.jacobi_eqs (V at the root, sqrt(q + 1) then sqrt(q) off the diagonal),
#   for q = 1, 2, 3, 5, 7 and V a range of multiples of the threshold (q - 1)/sqrt(q), does the top eigenvalue converge to
#   the Lean energy E(V) = 2 sqrt(q) cosh(arsinh(V/2) - eta) (bound_state_energy) when V > (q - 1)/sqrt(q), and to the
#   band edge 2 sqrt(q) when V <= (q - 1)/sqrt(q) (no bound state, bound_state_iff)? Below the band, does the bottom
#   eigenvalue at -V follow bound_state_energy_below? Does the root value of the free resolvent (E - J_0)^{-1}_{00}
#   equal rootGreen = 1/(2 sinh(eta + xi)) (green_unique), tend to sqrt(q)/(q - 1) at the band edge (rootGreen_zero),
#   and satisfy V G(E) = 1 at the bound state (bound_state_iff_green)?
#   HYPOTHESIS: yes to all: above threshold |top - E(V)| < 1e-9 at n = 4000; at or below threshold top - 2 sqrt(q) is
#   positive, below 1e-4 at n = 4000 and decreasing in n; the resolvent agrees with rootGreen to 1e-9.
#   REFUTES: any above-threshold (q, V) with |top - E(V)| > 1e-8 at n = 4000; any (q, V <= threshold) with
#   top - 2 sqrt(q) > 1e-3 at n = 4000, or not decreasing from n = 1000 to 2000 to 4000; any resolvent mismatch > 1e-8.
#   Stop (a Lean statement contradicted): any of the closed forms below (threshold_eq, root_identity, root_value,
#   energy_eq_exp, two_sinh_two_rapidity, rootGreen_zero, the residuals of RootEq/BulkEq/jacobi_eqs on the Lean bound
#   state) off by more than 1e-30 at 50 digits.
#   NODES: (none)
# Run: sage -python compute/sage/tree_trapping/tree_trapping.py > compute/receipts/2026-12-14_tree_trapping/log.txt
import math
import time

import mpmath as mp
import numpy as np
from scipy.linalg import eigvalsh_tridiagonal, solve_banded

mp.mp.dps = 50
T0 = time.time()
TOL_LEAN = mp.mpf("1e-30")
TOL_TOP = 1e-8
TOL_EDGE = 1e-3
TOL_GREEN = 1e-8
QS = [1, 2, 3, 5, 7]
DEPTHS = [1000, 2000, 4000]
FACTORS = [0.5, 0.9, 1.0, 1.05, 1.2, 1.5, 2.0, 3.0]
stops = []
refutes = []


def eta(q):
    return mp.log(q) / 2


def lean_energy(q, V):
    """bound_state_energy: E = 2 sqrt(q) cosh(arsinh(V/2) - eta)."""
    return 2 * mp.sqrt(q) * mp.cosh(mp.asinh(mp.mpf(V) / 2) - eta(q))


def threshold(q):
    return 2 * mp.sinh(eta(q))


def check(name, x, y):
    d = abs(mp.mpf(x) - mp.mpf(y))
    flag = "" if d < TOL_LEAN else "   <-- STOP"
    if d >= TOL_LEAN:
        stops.append(name)
    print("  %-58s diff %.2e%s" % (name, float(d), flag))


print("== A. Lean closed forms at 50 digits ==")
for q in [1, 2, 3, 5, 7, mp.mpf("2.5")]:
    e = eta(q)
    print("q = %s: threshold 2 sinh eta = %s" % (q, mp.nstr(threshold(q), 12)))
    check("threshold_eq: 2 sinh eta = (q - 1)/sqrt q", threshold(q), (q - 1) / mp.sqrt(q))
    check("two_sinh_two_rapidity: 2 sinh 2 eta = (q^2 - 1)/q", 2 * mp.sinh(2 * e), (q ** 2 - 1) / mp.mpf(q))
    if q != 1:
        check("rootGreen_zero: 1/(2 sinh eta) = sqrt q/(q - 1)", 1 / threshold(q), mp.sqrt(q) / (q - 1))
    for xi in [mp.mpf("0.01"), mp.mpf("0.3"), mp.mpf("1.7")]:
        lhs = mp.exp(e) * (mp.exp(xi) + mp.exp(-xi)) - (mp.exp(2 * e) + 1) * mp.exp(-e - xi)
        check("root_identity xi=%s" % xi, lhs, 2 * mp.sinh(e + xi))
        E = 2 * mp.sqrt(q) * mp.cosh(xi)
        d = mp.exp(-xi) / mp.sqrt(q)
        check("root_value xi=%s" % xi, E - (q + 1) * d, 2 * mp.sinh(e + xi))
        V = 2 * mp.sinh(e + xi)
        s = mp.asinh(V / 2)
        check("energy_eq_exp xi=%s" % xi, lean_energy(q, V), mp.exp(s) + q * mp.exp(-s))
        check("bound_state_energy recovers E xi=%s" % xi, lean_energy(q, V), E)
        # residuals of RootEq and BulkEq on psi_r = d^r, r <= 60
        psi = [d ** r for r in range(62)]
        rres = (q + 1) * psi[1] + V * psi[0] - E * psi[0]
        bres = max(abs(psi[r] + q * psi[r + 2] - E * psi[r + 1]) for r in range(60))
        check("RootEq residual on the Lean bound state xi=%s" % xi, rres, 0)
        check("BulkEq residual (r < 60) xi=%s" % xi, bres, 0)
        # Jacobi form: u_r = sqrt|S_r| psi_r
        S = [mp.mpf(1)] + [(q + 1) * mp.mpf(q) ** (r - 1) for r in range(1, 62)]
        u = [mp.sqrt(S[r]) * psi[r] for r in range(62)]
        j0 = V * u[0] + mp.sqrt(q + 1) * u[1] - E * u[0]
        j1 = mp.sqrt(q + 1) * u[0] + mp.sqrt(q) * u[2] - E * u[1]
        jr = max(abs(mp.sqrt(q) * u[r + 1] + mp.sqrt(q) * u[r + 3] - E * u[r + 2]) for r in range(58))
        check("jacobi_eqs residual xi=%s" % xi, max(abs(j0), abs(j1), jr), 0)


def jacobi(q, V, n):
    dg = np.zeros(n)
    dg[0] = V
    off = np.full(n - 1, math.sqrt(q))
    off[0] = math.sqrt(q + 1)
    return dg, off


def top(q, V, n):
    dg, off = jacobi(q, V, n)
    return eigvalsh_tridiagonal(dg, off, select="i", select_range=(n - 1, n - 1))[0]


def bottom(q, V, n):
    dg, off = jacobi(q, V, n)
    return eigvalsh_tridiagonal(dg, off, select="i", select_range=(0, 0))[0]


print()
print("== B. Top eigenvalue of the truncated Jacobi matrix against the Lean energy ==")
print("   (above threshold: top(n) - E_Lean; at or below: top(n) - 2 sqrt q, should shrink with n)")
for q in QS:
    edge = 2 * math.sqrt(q)
    Vc = float(threshold(q))
    if q == 1:
        Vs = [("V", v) for v in [0.05, 0.1, 0.5, 1.0, 2.0]]
    else:
        Vs = [("%.2f Vc" % f, f * Vc) for f in FACTORS]
        Vs.append(("vacuum (q^2-1)/q", (q * q - 1) / q))
        Vs.append(("old note 1.5/sqrt q", 1.5 / math.sqrt(q)))
    print("q = %d: 2 sqrt q = %.6f, threshold (q - 1)/sqrt q = %.6f, old note 1/sqrt q = %.6f"
          % (q, edge, Vc, 1 / math.sqrt(q)))
    for label, V in Vs:
        tops = [top(q, V, n) for n in DEPTHS]
        if V > Vc + 1e-12:
            EL = float(lean_energy(q, V))
            errs = [t - EL for t in tops]
            bad = abs(errs[-1]) > TOL_TOP
            if bad:
                refutes.append((q, label))
            extra = ""
            if label.startswith("vacuum"):
                extra = "  (q + 1 = %d)" % (q + 1)
            print("   %-20s V = %9.6f  E_Lean = %.12f  top - E_Lean at n = %s: %s%s%s"
                  % (label, V, EL, DEPTHS, " ".join("%.1e" % x for x in errs), extra, "   <-- REFUTES" if bad else ""))
        else:
            gaps = [t - edge for t in tops]
            bad = gaps[-1] > TOL_EDGE or not (gaps[0] > gaps[1] > gaps[2])
            if bad:
                refutes.append((q, label))
            print("   %-20s V = %9.6f  no bound state;  top - 2 sqrt q at n = %s: %s%s"
                  % (label, V, DEPTHS, " ".join("%.2e" % x for x in gaps), "   <-- REFUTES" if bad else ""))

print()
print("== B'. Below the band: bottom eigenvalue at -V against bound_state_energy_below ==")
for q in [2, 3, 5]:
    Vc = float(threshold(q))
    for f in [0.9, 1.2, 2.0]:
        V = -f * Vc
        b = bottom(q, V, 4000)
        if -V > Vc:
            EL = -float(2 * mp.sqrt(q) * mp.cosh(mp.asinh(-mp.mpf(V) / 2) - eta(q)))
            bad = abs(b - EL) > TOL_TOP
            if bad:
                refutes.append((q, "below %.1f" % f))
            print("   q = %d  V = %9.6f  E_Lean = %.12f  bottom - E_Lean = %.1e%s"
                  % (q, V, EL, b - EL, "   <-- REFUTES" if bad else ""))
        else:
            print("   q = %d  V = %9.6f  no bound state below; bottom + 2 sqrt q = %.2e" % (q, V, b + 2 * math.sqrt(q)))

print()
print("== C. The root Green function: (E - J_0)^{-1}_{00} at n = 4000 against rootGreen = 1/(2 sinh(eta + xi)) ==")
for q in [2, 3, 5, 7]:
    for xi in [1.0, 0.2, 0.05, 0.01]:
        n = 4000
        E = 2 * math.sqrt(q) * math.cosh(xi)
        dg, off = jacobi(q, 0.0, n)
        ab = np.zeros((3, n))
        ab[0, 1:] = -off
        ab[1, :] = E - dg
        ab[2, :-1] = -off
        rhs = np.zeros(n)
        rhs[0] = 1.0
        x = solve_banded((1, 1), ab, rhs)
        G = float(1 / (2 * mp.sinh(eta(q) + xi)))
        bad = abs(x[0] - G) > TOL_GREEN
        if bad:
            refutes.append((q, "green xi=%s" % xi))
        V = 1 / G
        ks = V * G
        print("   q = %d  xi = %5.2f  resolvent = %.12f  rootGreen = %.12f  diff %.1e   V = 1/G = %.6f  "
              "top(V) - E = %.1e%s" % (q, xi, x[0], G, x[0] - G, V, top(q, V, n) - E, "   <-- REFUTES" if bad else ""))
    print("   q = %d  band edge: sqrt q/(q - 1) = %.12f = 1/threshold" % (q, math.sqrt(q) / (q - 1)))

print()
print("== Summary ==")
print("Lean closed-form stops:", stops if stops else "none")
print("refuting rows:", refutes if refutes else "none")
print("wall time %.1f s" % (time.time() - T0))
