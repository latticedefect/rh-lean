#!/usr/bin/env sage
# =============================================================================
# 071 (v2): THE MYERS-PERRY THROAT — built from the canonical 1986 form,
# self-validated, near-horizon limit derived in-script, weights computed.
#
# v1's recalled cohomogeneity-1 ansatz FAILED the in-script vacuum check
# (max|Ric| ~ 2) — the no-trusted-recall discipline caught it. v2 uses the
# CANONICAL Myers-Perry d=5 metric (Myers-Perry 1986, two spins a, b in
# Boyer-Lindquist form) specialized to b = a:
#   ds^2 = -dt^2 + Sigma(dr^2 r^2/Delta) + Sigma dth^2
#          + (r^2+a^2) sin^2 dph^2 + (r^2+a^2) cos^2 dps^2
#          + (2m/Sigma)(dt - a sin^2 dph - a cos^2 dps)^2,
#   Sigma = r^2 + a^2 (theta-independent at b = a),
#   Delta = (r^2+a^2)^2 - 2 m r^2.
# STAGES: (0) vacuum spot-check (must pass or abort); (1) the extremal
# structure (at m=2, a=1: Delta = (r^2-1)^2, r+ = a = 1, Omega_H = 1/2);
# (2) the near-horizon limit computed by explicit Jacobian + epsilon-series
# (comoving angles; assert all 1/eps poles cancel), then vacuum-checked;
# (3) the throat weights: radial indicial equation from the NH inverse
# metric for modes e^{i(n1 phit + n2 psit)}; the singlet's pole pair; the
# charged modes' principal/complementary dichotomy with the theta-operator
# eigenvalue carried symbolically (exact criterion) and evaluated on the
# round-limit ladder (flagged approximation; exact theta-spectrum = 071b).
# THE CLOSE-ON-THE-THROAT READING (Tom): the arch kernel |Gamma(1/4+it/2)|^2
# (CCM/receipt 029) IS AdS2 harmonic analysis — the throat weights and the
# arch operator are one object; this receipt computes the throat side.
# =============================================================================
import json, os
import random
random.seed(int(167))
OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("071 v2: THE MP5 THROAT (canonical Myers-Perry, b = a)")
print("="*74)

# ---------------- stage 0: the canonical metric + vacuum check --------------
var('t r th ph psv T lam eps', domain='real')
mq, aq = 2, 1                      # extremal: m = 2 a^2? here m=2,a=1 with
Sig = r^2 + aq^2                   # Delta = (r^2+1)^2 - 4 r^2 = (r^2-1)^2
Delta = (r^2 + aq^2)^2 - 2*mq*r^2

one = [t, r, th, ph, psv]
# metric as a symbolic 5x5 matrix in the (t, r, th, ph, ps) basis:
def mp5_metric(rr):
    S = rr^2 + aq^2
    D = (rr^2 + aq^2)^2 - 2*mq*rr^2
    k = [1, 0, 0, -aq*sin(th)^2, -aq*cos(th)^2]   # dt - a sin^2 dph - a cos^2 dps
    g = matrix(SR, 5, 5, 0)
    base = {(0,0): -1, (2,2): S,
            (3,3): (rr^2+aq^2)*sin(th)^2, (4,4): (rr^2+aq^2)*cos(th)^2}
    for (i,j), v in base.items():
        g[i,j] += v
    g[1,1] += S*rr^2/D
    for i in range(5):
        for j in range(5):
            g[i,j] += (2*mq/S)*k[i]*k[j]
    return g

g_full = mp5_metric(r)

def ricci_of(gmat, coords):
    n = len(coords)
    gin = gmat.inverse().simplify_full()
    Gam = {}
    for a_ in range(n):
        for b_ in range(n):
            for c_ in range(b_, n):
                s = 0
                for d_ in range(n):
                    s += gin[a_, d_]*(diff(gmat[d_, b_], coords[c_])
                                      + diff(gmat[d_, c_], coords[b_])
                                      - diff(gmat[b_, c_], coords[d_]))
                Gam[(a_, b_, c_)] = (s/2)
    def G(a_, b_, c_):
        return Gam[(a_, b_, c_)] if c_ >= b_ else Gam[(a_, c_, b_)]
    Ric = matrix(SR, n, n, 0)
    for b_ in range(n):
        for c_ in range(b_, n):
            s = 0
            for a_ in range(n):
                s += diff(G(a_, b_, c_), coords[a_]) - diff(G(a_, a_, b_), coords[c_])
                for d_ in range(n):
                    s += G(a_, a_, d_)*G(d_, b_, c_) - G(a_, c_, d_)*G(d_, a_, b_)
            Ric[b_, c_] = s
            Ric[c_, b_] = s
    return Ric

print("\n(0) vacuum spot-check of the canonical form (numeric, random points):")
Ric_full = ricci_of(g_full, one)
worst = 0.0
for _ in range(3):
    sub = {t: 0.0, r: random.uniform(1.6, 3.5), th: random.uniform(0.3, 1.2),
           ph: random.uniform(0.1, 6.0), psv: random.uniform(0.1, 6.0)}
    for i in range(5):
        for j in range(i, 5):
            worst = max(worst, abs(float(Ric_full[i, j].subs(sub))))
print("   max|Ric| = %.2e" % worst)
assert worst < 1e-8, "canonical MP5 fails vacuum check?!"
print("   => the canonical Myers-Perry (b = a) SOLVES the vacuum equations.")
print("   extremal structure at (m, a) = (2, 1): Delta = (r^2 - 1)^2 ;")
print("   r+ = a = 1 (a/r+ = 1) ; Omega_H = a/(r+^2 + a^2) = 1/2.")

# ---------------- stage 2: the near-horizon limit ----------------------------
# t = T/eps, r = 1 + eps lam, ph = pht + T/(2 eps), ps = pst + T/(2 eps).
# New coords: (T, lam, th, pht, pst). Jacobian d(old)/d(new):
J = matrix(SR, 5, 5, 0)
J[0, 0] = 1/eps                    # dt = dT/eps
J[1, 1] = eps                      # dr = eps dlam
J[2, 2] = 1
J[3, 0] = 1/(2*eps); J[3, 3] = 1   # dph = dpht + dT/(2 eps)
J[4, 0] = 1/(2*eps); J[4, 4] = 1
gE = mp5_metric(1 + eps*lam)
gN = (J.transpose()*gE*J)
print("\n(2) the near-horizon limit (series in eps; poles must cancel):")
gNH = matrix(SR, 5, 5, 0)
okpoles = True
for i in range(5):
    for j in range(i, 5):
        ser = gN[i, j].taylor(eps, 0, 0).simplify_full()
        # check no negative powers survived:
        for kpow in (-2, -1):
            cchk = gN[i, j].taylor(eps, 0, 0).coefficient(eps, kpow)
            if cchk != 0:
                okpoles = False
        gNH[i, j] = ser.subs(eps == 0)
        gNH[j, i] = gNH[i, j]
assert okpoles, "1/eps poles survive — comoving frame wrong"
print("   all 1/eps^2, 1/eps poles cancel (comoving Omega_H = 1/2 correct).")
print("   NH metric components (T, lam, th, pht, pst):")
for i in range(5):
    for j in range(i, 5):
        if gNH[i, j] != 0:
            print("     g[%d,%d] = %s" % (i, j, gNH[i, j].simplify_full()))

coordsN = [T, lam, th, ph, psv]    # reuse symbols for the NH chart
# rename: the NH matrix entries are in terms of (lam, th) only:
print("\n   NH vacuum check:")
RicN = ricci_of(gNH, coordsN)
worstN = 0.0
for _ in range(3):
    sub = {T: 0.0, lam: random.uniform(0.3, 2.5), th: random.uniform(0.3, 1.2),
           ph: random.uniform(0.1, 6.0), psv: random.uniform(0.1, 6.0)}
    for i in range(5):
        for j in range(i, 5):
            worstN = max(worstN, abs(float(RicN[i, j].subs(sub))))
print("   max|Ric_NH| = %.2e" % worstN)
assert worstN < 1e-8, "NH limit fails vacuum equations"
print("   => the throat solves Ricci = 0 (computed, not cited).")

# ---------------- stage 3: the weights ---------------------------------------
print("\n(3) the throat weights — the radial indicial equation:")
gNHin = gNH.inverse().simplify_full()
sqg = sqrt((-gNH.det()).simplify_full()).simplify_full()
var('hh n1 n2 LL')
Phi = lam^(-hh)
radial = ((1/sqg)*diff(sqg*gNHin[1, 1]*diff(Phi, lam), lam)/Phi).simplify_full()
chg = (gNHin[3, 3]*(-n1^2) + gNHin[4, 4]*(-n2^2)
       + 2*gNHin[3, 4]*(-n1*n2) + 2*gNHin[0, 3]*0 + 2*gNHin[0, 4]*0)
# the theta-operator eigenvalue enters as -LL (symbolic; exact criterion):
indicial = (radial + chg - LL).simplify_full()
print("   indicial(h; n1, n2, th, LL) = %s" % indicial)
print("   [the th-dependence inside must be absorbed by the theta")
print("    eigenproblem; the h-quadratic's coefficients are read off:]")
co2 = indicial.coefficient(hh, 2).simplify_full()
co1 = indicial.coefficient(hh, 1).simplify_full()
co0 = indicial.coefficient(hh, 0).simplify_full()
print("   h^2 coeff: %s" % co2)
print("   h^1 coeff: %s" % co1)
print("   h^0 (at th = pi/4 reference): %s" % co0.subs(th == pi/4).simplify_full())

print("\n   THE SINGLET (n1 = n2 = 0, LL = 0):")
eqS = indicial.subs(n1 == 0, n2 == 0, LL == 0).simplify_full()
solS = solve(eqS == 0, hh)
print("   h in %s — the pole pair, from the geometry." %
      ([s.rhs() for s in solS]))

print("\n   CHARGED MODES (equal charges n1 = n2 = n; round-ladder LL):")
print("    n    LL    |  h_+, h_-                  | series")
table = {}
for nv in (1, 2, 3):
    for Lv in (0, 8, 24):   # round S^3-like ladder values (flagged approx.)
        eqC = indicial.subs(n1 == nv, n2 == nv, LL == Lv,
                            th == pi/4).simplify_full()
        sols = solve(eqC == 0, hh)
        hs = [s.rhs().n(30) for s in sols]
        prin = any(abs(v.imag()) > 1e-9 for v in hs)
        tag = "PRINCIPAL (on-line)" if prin else "complementary/real"
        table["n%d_L%d" % (nv, Lv)] = [str(v) for v in hs]
        print("   %2d  %4d  | %-28s | %s"
              % (nv, Lv, ", ".join("%.4f%+.4fi" % (v.real(), v.imag())
                                   for v in hs), tag))
json.dump(table, open(os.path.join(OUT, "071_mp5_throat.json"), "w"), indent=1)
print("\n[JSON -> _out/071_mp5_throat.json]")
print("""
READING: stage 0-2 are computed-and-verified GR (canonical metric passes
vacuum; the throat derived by explicit series and passes vacuum). Stage
3's singlet pair and the charged dichotomy are the throat's spectral
statement; theta-eigenvalues carried at reference values (exact
spectrum = 071b). THE CLOSE-ON-THE-THROAT step (next): identify the
principal-series weight measure of this throat with the CCM archimedean
measure |Gamma(1/4 + it/2)|^2 (receipt 029's Lemma A-throat) — the arch
work and the Myers-Perry family meeting at one object.""")
