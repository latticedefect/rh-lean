# =============================================================================
# 33_rh_as_phase_transition_closure.sage  --  RH as the PHASE TRANSITION (non-perfect phase closure),
#   the geometric route (Tom): the jitterbug / collective-closure dichotomy IS the critical line.
#
#   THE ROUTE (grounded in Ch4 §4.3.4 "light is what closes, mass is what doesn't" + Ch13 §13.1.8
#   "phase closure = the critical line" + Ch5 §5.5.8 "the spectral split IS the matter phase transition"):
#
#   A collective jitterbug mode propagates iff its phase CLOSES. Two cycles must close at once:
#     color cycle (period n_c = 3, the 3 Fano/Miller planes) and phase cycle (period Z_A²−1 = 143).
#   - PHOTON: N_γ = lcm(3, 143) = 429 = n_c(Z_A²−1); gcd(3,143)=1 ⇒ BOTH close EXACTLY ⇒ propagates,
#     massless, "perfectly color-balanced." This is the Eisenstein / DC / ζ mode.
#   - MATTER: one cell short — electron N_e = σ₁·n_e = 4·107 = 428 = N_γ−1; the un-returned phase 2π/143
#     IS the rest mass. Standing wave, trapped. The cuspidal modes.
#   The matter brick is a tetrahedron (E₈ A₂-plaquette): quark = 1 tetra, meson(pion) = 2 (the q q̄ stella
#   octangula whose intersection is the OCTAHEDRON), baryon = 3. Jitterbug t = the order parameter
#   (t=1 cuboctahedron = flat-spacetime Higgs saddle; t→0 octahedron→point = compression = GRAVITY = dimension collapse).
#
#   THE PHASE TRANSITION = THE RAMANUJAN BOUNDARY |λ| = 2√q, made operational here:
#   each B₂(167) eigenvalue λ gives the Ihara non-backtracking amplitude u solving q u² − λ u + 1 = 0.
#   - |λ| < 2√q (cuspidal, Deligne): discriminant < 0 ⇒ u = e^{±iθ}/√q is a PURE PHASE on |u| = 1/√q
#     ⇒ the walk CLOSES (standing wave) ⇒ under u = q^{-s}, exactly Re(s) = 1/2 ⇒ MATTER on the critical line.
#   - λ = q+1 = 3 > 2√2 (Eisenstein photon): discriminant > 0 ⇒ u REAL (u = 1 or 1/q) ⇒ the walk PROPAGATES
#     (DC backbone, off the resonance circle) ⇒ PHOTON, "passes."
#   So |λ| = 2√q is the closure↔propagation phase transition; graph-RH = ALL cuspidal modes below it
#   (all on the line); ζ = the one mode above it (the photon spine). RH = the transition sits at Re(s)=1/2.
#
#   TIER: [theorem] for the amplitude/phase-closure facts (quadratic + Deligne) and the closure-count
#   integers; [identification] for "RH = the closure phase transition / jitterbug" (the geometric route).
# =============================================================================

from sage.all import BrandtModule, CDF, RR, sqrt, lcm, gcd, PolynomialRing, QQ

q = 2; p = 167
print("=" * 92)
print(" 33  RH as the PHASE TRANSITION — the collective-closure dichotomy IS the critical line")
print("=" * 92)

# -----------------------------------------------------------------------------
# PART 1 — the phase transition at the Ramanujan boundary |λ| = 2√q: closure (matter, on the line)
#          vs propagation (photon, off). Operational on the actual B₂(167) spectrum.
# -----------------------------------------------------------------------------
B = BrandtModule(p).hecke_matrix(q)
ev = sorted((z.real() for z in B.charpoly().roots(CDF, multiplicities=False)))
ram = 2*float(sqrt(RR(q)))                                   # 2√q = the transition point
print(f"\n PART 1 — phase transition at the Ramanujan boundary |λ| = 2√q = {ram:.4f}:")
print("   eigenvalue λ    q u²−λu+1=0  →  amplitude u            closes? (|u|=1/√q)   reading")
print("   " + "-"*84)
closes = props = 0
for lam in ev:
    disc = lam*lam - 4*q
    if disc < 0:                                             # pure phase: u = (λ ± i√|disc|)/(2q), |u|=1/√q
        umod = float(sqrt(RR(1)/RR(q)))
        tag = f"|u|={umod:.4f}=1/√q  CLOSES → Re(s)=½"; reading = "MATTER (standing wave, critical line)"
        closes += 1
    else:                                                    # real u: propagates
        u1 = (lam + float(sqrt(RR(disc))))/(2*q); u2 = (lam - float(sqrt(RR(disc))))/(2*q)
        tag = f"u={u1:.3f},{u2:.3f} REAL  PROPAGATES"; reading = "PHOTON (DC, passes, off-circle)"
        props += 1
    if abs(lam - 3) < 1e-6 or closes <= 2 or props <= 1:
        print(f"   {lam:+8.4f}      {tag:<34} {reading}")
print(f"   ...  TOTAL: {closes} eigenvalues CLOSE (|λ|<2√q, on the critical line) + {props} PROPAGATE (photon λ=q+1=3).")
print(f"   graph-RH = all {closes} cuspidal modes below the transition ⇒ all on Re(s)=½ (Deligne). The photon is the 1 above.")

# -----------------------------------------------------------------------------
# PART 2 — the collective-closure arithmetic (Ch4 §4.3.4): the photon closes, matter is one short.
# -----------------------------------------------------------------------------
n_c = 3; ZA = 12; phase_cycle = ZA**2 - 1                    # 143 = cavity 144 minus the Eisenstein mode
N_gamma = lcm(n_c, phase_cycle)
sigma1 = 4; n_e = 107; N_e = sigma1 * n_e
print(f"\n PART 2 — collective closure: color cycle n_c={n_c}, phase cycle Z_A²−1={phase_cycle}=11·13")
print(f"   gcd(n_c, Z_A²−1) = gcd({n_c},{phase_cycle}) = {gcd(n_c, phase_cycle)}  ⇒ coprime ⇒ PERFECT color balance ⇒ photon closes")
print(f"   PHOTON  N_γ = lcm({n_c},{phase_cycle}) = {N_gamma} = n_c(Z_A²−1)  → both cycles close EXACTLY → massless, propagates")
print(f"   ELECTRON N_e = σ₁·n_e = {sigma1}·{n_e} = {N_e} = N_γ − 1 = {N_gamma}−1  → ONE short → phase deficit 2π/{phase_cycle} = rest mass")
print(f"   matter bricks (E₈ A₂-tetrahedra): quark = 1 tetra · meson(π) = 2 (q q̄ stella octangula ∩ = OCTAHEDRON) · baryon = 3")

# -----------------------------------------------------------------------------
# PART 3 — the synthesis + honest assessment of the route.
# -----------------------------------------------------------------------------
print("\n" + "=" * 92)
print(" READ — RH as the phase transition (the geometric route)")
print("=" * 92)
print(" * THE TRANSITION is |λ|=2√q: below it the Ihara amplitude is a pure phase on |u|=1/√q (the walk CLOSES =")
print("   standing wave = MATTER = the critical line Re(s)=½, by Deligne); at/above it u is REAL (PROPAGATES =")
print("   PHOTON = the Eisenstein/ζ/DC mode that 'passes, perfectly color-balanced'). So the spectral split")
print("   (photon | matter) IS a phase transition, and its critical surface IS the critical line. [§5.5.8, §13.1.8]")
print(" * THE M3 WALL, REFRAMED: ζ is not an 'unbounded deficiency' (receipt 31) — it is the PERFECTLY-CLOSED")
print("   photon mode (N_γ=429=lcm(3,143), gcd=1 = color balance). Classical RH = the global closure phase")
print("   transition sits exactly at Re(s)=½: the photon (perfect closure) is the boundary, the primes/matter")
print("   (non-perfect closure, the 428-type defects) sit symmetrically around it on the line.")
print(" * THE CANDIDATE NEW HANDLE (honest): the closure arithmetic — color/phase coprimality gcd(n_c,Z_A²−1)=1")
print("   = 'perfect color balance' = the photon closes — is a RIGID integer condition, not a Ramanujan bound.")
print("   IF classical RH ⟺ the global color-phase closure transition at the line, the lever is this closure")
print("   arithmetic, NOT Deligne. Lifting it to control ζ's global zeros is the SAME open adelic lift — but the")
print("   route is now geometric (the jitterbug phase transition), where ζ is the photon, not an exception. [identification; the lift stays open]")
print("=" * 92)
