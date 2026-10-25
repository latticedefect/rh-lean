# =============================================================================
# 15_phase_closure_critical_line.sage — phase closure IS the graph-RH critical line.
#
# WHY: the framework reads the primes/eigenvalues as resonance eigenfrequencies (the
#   resonation-cavity view, Ch13 §13.1.4). This receipt makes the resonance reading of
#   graph-RH literal: each eigenvalue lambda of B_2(167) gives an Ihara amplitude u
#   solving the non-backtracking quadratic  q u^2 - lambda u + 1 = 0  (q=2). A closed
#   non-backtracking walk is a STANDING WAVE — it "closes," i.e. resonates — iff u is a
#   PURE PHASE on the circle |u| = 1/sqrt(q). For cuspidal eigenvalues (|lambda| <= 2 sqrt q,
#   Deligne 1974) the discriminant lambda^2 - 4q < 0, so u = e^{+-i theta}/sqrt(q): pure
#   phase, |u| = 1/sqrt(q) EXACT. The Eisenstein eigenvalue lambda = q+1 = 3 (the photon /
#   DC mode) gives real u = {1, 1/q}: it does NOT sit on the resonance circle (it is the
#   backbone, not a standing-wave overtone). Under u = q^{-s} the resonance circle
#   |u| = 1/sqrt(q) is exactly Re(s) = 1/2. So:  phase closure = resonance = critical line.
#
# RESULT: all 14 cuspidal eigenvalues of B_2(167) land on |u| = 1/sqrt(2) = 0.70711
#   exactly; the Eisenstein lambda=3 gives real u (the photon DC backbone).
#
# TIER: [theorem] — exact algebra (the quadratic) + Deligne 1974 (the cuspidal bound).
#   The "standing wave / resonance / phase closure" reading is [identification] but it is
#   anchored to the exact |u| = 1/sqrt(q) fact, not a metaphor floating free.
# =============================================================================

from sage.all import BrandtModule, CDF, sqrt

q = 2
B = BrandtModule(167).hecke_matrix(2)
evs = sorted(set([CDF(e) for e in B.eigenvalues()]), key=lambda z: z.real())
res_circle = 1 / sqrt(2.0)

print("  lambda        u = (lambda + sqrt(lambda^2 - 4q)) / (2q)        |u|       on resonance circle?")
print("  " + "-" * 84)
for lam in evs:
    u = (lam + (lam*lam - 4*q).sqrt()) / (2*q)
    on = abs(abs(u) - res_circle) < 1e-9
    tag = ("  <-- EISENSTEIN photon (DC backbone, real u)" if abs(lam-3) < 1e-6
           else "  standing wave (closes / resonates)" if on else "  OFF-resonance")
    print(f"  {lam.real():+8.4f}   u = {complex(u):+.4f}     |u| = {abs(u):.5f}   {str(on):5s}{tag}")

cusp = [lam for lam in evs if abs(lam - 3) > 1e-6]
allc = all(abs(abs((lam + (lam*lam-4*q).sqrt())/(2*q)) - res_circle) < 1e-9 for lam in cusp)
print(f"\n  resonance circle 1/sqrt(q) = {res_circle:.5f}")
print(f"  all {len(cusp)} cuspidal walks on |u| = 1/sqrt(q): {allc}")
print("  => phase closure = resonance = the critical line:  |u| = 1/sqrt(q) <=> Re(s) = 1/2.")
