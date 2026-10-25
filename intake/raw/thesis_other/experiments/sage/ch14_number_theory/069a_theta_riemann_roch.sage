#!/usr/bin/env sage
# =============================================================================
# 069a: THE THETA RIEMANN-ROCH (van der Geer-Schoof) — the rails.
#
# Source pulled 2026-06-12: vdG-Schoof, "Effectivity of Arakelov divisors
# and the theta divisor of a number field" (math/9802121, Selecta Math 6
# (2000) 377-398; Refs/_inbox/vdgeer_schoof_arakelov_theta.pdf, pp. 1-8
# read). THE OBJECT: h0(D) = log SUM_{f in I} e^{-pi ||f||_D^2} — the
# section count in the GAUSSIAN (= throat-vacuum) regularization — with
# the EXACT Riemann-Roch (their Prop 1, proof = Poisson/Hecke FE):
#     h0(D) - h0(kappa - D) = deg(D) - (1/2) log|Delta|.
# WHY THE PROGRAM CARES: (i) for Q the RR difference is EXACTLY LINEAR in
# the dilation coordinate — the steady soliton's linear clock f = at + b
# as an arithmetic identity (the canonical counterterm with ZERO anomaly,
# on the theta-smoothed count); (ii) for Q(sqrt5) the theta divisor's
# period is the regulator log(phi) — the golden clock; (iii) the inch
# becomes the SHARP-vs-GAUSSIAN cutoff comparison (Connes' bi-cutoff
# deficiency vs this exact-RR count) — the prolate angle with an exact
# identity anchoring one side.
# THIS RECEIPT: the rails. (A) Q: h0(D_x) - h0(D_{-x}) = x at machine
# precision; the slope dh0/dx -> 1 (canonical, no excess); the crease
# value h0(0) = log theta(i). (B) Q(sqrt5): h0 on the degree-0 line is
# periodic with period R = log phi; the canonical RR with deg kappa =
# log 5 verified on a grid. (C) the bridge POSED: the Connes-side
# counterterm slope (2 ln Lambda per sign-fold) vs the RR slope under
# the matching x <-> ln(Lambda^2-scale) — the named receipt 069b.
# =============================================================================
import mpmath as mp
import numpy as np
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.mp.dps = 30

print("="*74)
print("069a: THE THETA RIEMANN-ROCH — rails (vdG-Schoof Prop 1)")
print("="*74)

# ---------------- PART A: F = Q ----------------------------------------------
def h0_Q(x):
    t = mp.e**(-2*x)
    s = mp.mpf(1)
    n = 1
    while True:
        term = 2*mp.e**(-mp.pi*n*n*t)
        s += term
        if term < mp.mpf(10)**(-(mp.mp.dps+5)) and n > 3:
            break
        n += 1
    return mp.log(s)

print("\nPART A — F = Q: the exact linear clock h0(D_x) - h0(D_{-x}) = x")
print("    x    |  h0(x)        |  RR dev       | dh0/dx (num)")
XS = [mp.mpf(v)/4 for v in range(0, 13)]
rows = []
for x in XS:
    h = h0_Q(x); hm = h0_Q(-x)
    dev = h - hm - x
    dh = (h0_Q(x + mp.mpf('1e-8')) - h0_Q(x - mp.mpf('1e-8')))/mp.mpf('2e-8')
    rows.append((float(x), float(h), float(dev), float(dh)))
    print("  %5.2f  | %12.8f | %+12.3e | %10.8f"
          % (float(x), float(h), float(dev), float(dh)))
assert max(abs(r[2]) for r in rows) < 1e-25, "RR linear clock failed"
h0_crease = h0_Q(mp.mpf(0))
theta_i = mp.pi**mp.mpf('0.25')/mp.gamma(mp.mpf(3)/4)
print("  crease value h0(0) = %.12f = log theta(i) = log(pi^{1/4}/Gamma(3/4))"
      % float(h0_crease))
assert abs(h0_crease - mp.log(theta_i)) < mp.mpf(10)**(-20)
print("  => RR EXACT at <=1e-25 across the sweep; slope -> 1 (canonical,")
print("     zero anomaly) — the steady linear clock as an arithmetic identity.")

# ---------------- PART B: F = Q(sqrt5) ----------------------------------------
# O_F = Z[phi], embeddings a+b*phi -> (a+b*phi, a+b*phibar); the degree-0
# divisors D_x with infinite coordinates (x, -x); k0(x) = theta sum over
# the unit-ideal lattice with metrics e^{-2x}, e^{+2x}.
PHI = (1 + mp.sqrt(5))/2
PHB = (1 - mp.sqrt(5))/2

def h0_Q5(x, xcap=60):
    t1 = mp.e**(-2*x); t2 = mp.e**(2*x)
    s = mp.mpf(0)
    B = int(xcap)
    for a in range(-B, B+1):
        for b in range(-B, B+1):
            v1 = a + b*PHI; v2 = a + b*PHB
            q = t1*v1*v1 + t2*v2*v2
            if q < 80:
                s += mp.e**(-mp.pi*q)
    return mp.log(s)

R5 = mp.log(PHI)
print("\nPART B — F = Q(sqrt5): the golden clock (period = log phi) + RR")
print("    x      |  h0(D_x)      |  h0(x + log phi)  | period dev")
for xv in (mp.mpf(0), mp.mpf('0.1'), mp.mpf('0.2'), mp.mpf('0.33')):
    h1 = h0_Q5(xv); h2 = h0_Q5(xv + R5)
    print("  %7.4f  | %12.9f | %14.9f    | %+9.2e"
          % (float(xv), float(h1), float(h2), float(h2 - h1)))
    assert abs(h2 - h1) < mp.mpf(10)**(-15)
print("  => h0 periodic with period R = log(phi) = %.12f — the golden unit" % float(R5))
print("     clock IS the theta divisor's exact period (vdG-S Ex. 2 verified).")

# canonical RR: kappa has ideal part (1/sqrt5) i.e. the inverse different;
# deg kappa = log 5; check h0(D) - h0(kappa - D) = deg D - (1/2) log 5 on
# divisors D = (ideal O_F; coords (u, u)) with deg D = 2u:
def h0_Q5_gen(u1, u2, ideal_scale=1, B=60):
    t1 = mp.e**(-2*u1); t2 = mp.e**(-2*u2)
    s = mp.mpf(0)
    for a in range(-B, B+1):
        for b in range(-B, B+1):
            v1 = (a + b*PHI)*ideal_scale; v2 = (a + b*PHB)*ideal_scale
            q = t1*v1*v1 + t2*v2*v2
            if q < 80:
                s += mp.e**(-mp.pi*q)
    return mp.log(s)

print("\n  canonical duality (deg kappa = log 5; kappa - D coords = -u with")
print("  ideal the inverse different (1/sqrt5)O_F):")
S5 = mp.sqrt(5)
for u in (mp.mpf('0.0'), mp.mpf('0.3'), mp.mpf('0.7')):
    lhs = h0_Q5_gen(u, u) - h0_Q5_gen(-u, -u, ideal_scale=1/S5)
    rhs = 2*u - mp.log(5)/2
    print("    u = %.1f : h0(D) - h0(k-D) = %+12.9f  vs  degD - (1/2)log5 = %+12.9f"
          "  dev %.1e" % (float(u), float(lhs), float(rhs), float(abs(lhs-rhs))))
    assert abs(lhs - rhs) < mp.mpf(10)**(-15)
print("  => the EXACT archimedean Riemann-Roch verified in-engine for the")
print("     golden field (Poisson/Hecke FE, their Prop 1).")

print("""
PART C — THE BRIDGE (receipt 069b, posed): the sharp bi-cutoff count
(Connes B_Lambda; deficiency = the zeros) vs this Gaussian count (exact
RR, zero anomaly). Matching: deg D = x <-> the window scale (the trace
counterterm 2F(0) ln Lambda per sign-fold, Cor 15.2). The inch in this
language = the sharp-vs-Gaussian cutoff difference = the prolate angle
(LPS), now with an EXACT identity anchoring the Gaussian side. The
program's three doors gain a fourth equivalent face: RH = the sharp
count tracks the exact-RR count (von Mangoldt's N(T) vs theta-RR's
prediction). Next: (i) read pp. 9-21 (the genus, the two-variable zeta
— Lagarias-Rains territory); (ii) 069b = compute the bi-cutoff
dimension surrogate (the 034c density integral) against dh0/dx at
matched scale, both fields Q and Q(sqrt5).""")
json.dump({"Q_rows": rows, "h0_crease": float(h0_crease),
           "R5": float(R5)},
          open(os.path.join(OUT, "069a_theta_rr.json"), "w"), indent=1)
print("[JSON -> _out/069a_theta_rr.json]")
