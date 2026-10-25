# =============================================================================
# 37_jitterbug_kerr_tetrahedron_critical_gap.sage  --  continuing the transformation: the jitterbug
#   collapse + the Kerr radial cascade + the matter TETRAHEDRON trapped AT THE CRITICAL GAP = the bridge target.
#
#   Tom: "continue the transformation, link to the kerr geometry and push to octahedron, tetrahedron at the
#   critical gap." Grounded in Ch4 §4.3.2 (jitterbug v(t)), §4.3.4 (jitterbug shapes ≠ matter tetrahedron;
#   compression TRAPS the tetrahedron), §5.5.6 (the phonon mass gap), receipt 34 (the closure fold + Kerr cascade).
#
#   THE TRANSFORMATION (the SPACETIME CELL, 12-vertex jitterbug v(t)={(±1,±t,0) & cyclic}):
#     t=φ  icosahedron      — SHEAR / EM channel (golden/quasicrystal)
#     t=1  cuboctahedron    — flat spacetime = the Higgs saddle = the PHOTON = the closure-fold CRITICAL POINT
#     t=1/φ small icosahedron
#     t=0  octahedron       — full COMPRESSION = GRAVITY; then → 2D → 1D → point (BKL collapse, dimension collapse)
#   The 4-vertex MATTER TETRAHEDRON (E₈ A₂-plaquette: 3 roots pairwise ⟨·⟩=+1 plus origin, edge²=2) is NOT a v(t)
#   stage — it is the matter brick the compression collapse TRAPS: quark=1 tetra, meson=2, baryon=3 (§4.3.4, §12.2.3).
#
#   AT THE CRITICAL GAP: the closure fold sits at |λ|=2√q=2√2 (receipt 34). The 14 matter (orbit-b) modes pile up
#   just below it; the top one is |λ₂|≈2.639. The "critical gap" is the room between the top matter mode and (i) the
#   photon λ=3 (the YM/mass gap 3−|λ₂|), and (ii) the fold 2√2 (the Ramanujan/closure gap 2√2−|λ₂|). The matter
#   tetrahedron freezes IN this gap — and orbit-b lifts there to F₄(26)=Aut(J₃(𝕆)) at the Kerr ISCO 27 (the bridge).
#
#   KERR LINK (receipt 34): the radial cascade r/M∈{1,2,4,9} with period exponent x^{3/2}: horizon/ergosphere geom
#   mean √2 = the q=2 Ramanujan circle; photon-sphere 4^{3/2}=8=rank E₈; ISCO 9^{3/2}=27=n_c³=|det B₂(167)|=dim J₃(𝕆).
#   The infall horizon→ISCO = the compression = the jitterbug collapse; the ISCO is where matter (the tetrahedron =
#   the F₄/J₃(𝕆) bridge target) is trapped — the deepest stable orbit.
#
#   TIER: [computation] for the jitterbug shapes, the gaps, the Kerr radii; [identification] for "the trapped
#   tetrahedron at the critical gap = the orbit-b→F₄(26) bridge target at the Kerr ISCO 27=J₃(𝕆)".
# =============================================================================

from sage.all import BrandtModule, CDF, RR, sqrt, matrix, QQ, vector

phi = (1+float(sqrt(RR(5))))/2; q = 2; p = 167
print("=" * 92)
print(" 37  continuing the transformation — jitterbug collapse + Kerr cascade + matter tetrahedron at the gap")
print("=" * 92)

# -----------------------------------------------------------------------------
# PART 1 — the jitterbug transformation v(t): the 12-vertex spacetime-cell shapes and their channels.
# -----------------------------------------------------------------------------
def jitterbug_vertices(t):
    base = [(1,t,0),(1,-t,0),(-1,t,0),(-1,-t,0)]
    verts = set()
    for (a,b,c) in base:
        verts |= {(a,b,c),(c,a,b),(b,c,a)}        # cyclic permutations
    return sorted(verts)
print("\n PART 1 — the jitterbug v(t)={(±1,±t,0) & cyclic}: the spacetime-cell transformation")
print("   t        shape              #distinct verts   channel / framework reading")
print("   " + "-"*78)
for (t, name, rd) in [(phi,"icosahedron","SHEAR = EM (golden / quasicrystal), t→φ"),
                      (1.0,"cuboctahedron","flat spacetime = Higgs saddle = PHOTON = closure-fold CRITICAL POINT"),
                      (1/phi,"small icosahedron","golden Galois conjugate"),
                      (0.0,"octahedron","COMPRESSION = GRAVITY, t→0; then →2D→1D→point (dimension collapse)")]:
    vv = jitterbug_vertices(t); nd = len({tuple(round(x,6) for x in v) for v in vv})
    print(f"   {t:5.3f}    {name:<17}  {nd:>3}              {rd}")
print("   the 4-vertex MATTER TETRAHEDRON (E₈ A₂-plaquette, edge²=2) is NOT a v(t) stage — compression TRAPS it:")
print("   quark = 1 tetra · meson = 2 (stella octangula ∩ = octahedron) · baryon = 3.  [§4.3.4 / §12.2.3]")

# -----------------------------------------------------------------------------
# PART 2 — the critical gap: where the matter tetrahedron freezes (B₂(167) spectrum vs the fold).
# -----------------------------------------------------------------------------
B = BrandtModule(p).hecke_matrix(q)
ev = sorted((z.real() for z in B.charpoly().roots(CDF, multiplicities=False)))
photon = max(ev); matter = [e for e in ev if abs(e-photon) > 1e-6]
lam2 = max(abs(e) for e in matter); fold = 2*float(sqrt(RR(q)))
ym_gap = photon - lam2; closure_gap = fold - lam2
print(f"\n PART 2 — the critical gap (where matter freezes): fold at 2√q = {fold:.4f}, photon λ = {photon:.1f}")
print(f"   top matter mode |λ₂| = {lam2:.4f}")
print(f"   YM / mass gap   (photon − |λ₂|)  = {ym_gap:.4f}   = ω²_min of the matter phonon (§5.5.6)")
print(f"   closure gap     (2√q − |λ₂|)     = {closure_gap:.4f}  = room between the top matter mode and the fold")
print(f"   ⇒ the 14 matter (orbit-b) modes pile up in [−2√q, 2√q] just below the fold; the matter tetrahedron")
print(f"     freezes IN this gap, and orbit-b lifts there to F₄(26)=Aut(J₃(𝕆)) — the bridge.")

# -----------------------------------------------------------------------------
# PART 3 — the Kerr radial cascade: the collapse horizon→ISCO, and the ISCO = the bridge target.
# -----------------------------------------------------------------------------
detB = abs(B.det())
print(f"\n PART 3 — Kerr radial cascade (the compression infall = the jitterbug collapse):")
print("   r/M   x^(3/2)     stage / framework level")
print("   " + "-"*66)
for r in [1,2,4,9]:
    val = float(RR(r)**(RR(3)/2))
    tag = {1:"horizon (a=M) — the closure fold radius 1/√q",
           2:"ergosphere — geom mean √(1·2)=√2 = q=2 Ramanujan circle = critical line",
           4:"photon sphere 4^(3/2)=8 = rank E₈ (the 8D level)",
           9:f"ISCO 9^(3/2)=27 = n_c³ = |det B₂(167)|={detB} = dim J₃(𝕆) = the F₄ BRIDGE TARGET"}[r]
    print(f"   {r:>2}    {val:6.3f}     {tag}")
print("   infall horizon→ISCO = compression = jitterbug collapse; the ISCO (deepest stable orbit) is where the")
print("   matter tetrahedron is TRAPPED — the octonion J₃(𝕆)/F₄(26) bridge target sits at the bottom of the cascade.")

# -----------------------------------------------------------------------------
# PART 4 — the synthesis.
# -----------------------------------------------------------------------------
print("\n" + "=" * 92)
print(" READ — the continued transformation = the bridge, geometrically")
print("=" * 92)
print(" * THE TRANSFORMATION runs: cuboctahedron (t=1, PHOTON, the closure-fold CRITICAL POINT = Re(s)=½) →")
print("   octahedron (t=0, GRAVITY compression, dimension collapse) → and the collapse TRAPS the 4-vertex MATTER")
print("   TETRAHEDRON (the quark) AT THE CRITICAL GAP (just below the fold 2√q). This is the photon→gravity→matter")
print("   cascade = the closure fold (receipt 34) continued into the matter sector.")
print(" * THE KERR LINK: the radial infall horizon(1M)→ergosphere(√2 = critical line)→photon-sphere(8=E₈)→ISCO")
print("   (27=J₃(𝕆)) IS the compression. The matter tetrahedron freezes at the ISCO = the F₄(26)=Aut(J₃(𝕆)) BRIDGE")
print("   TARGET — the deepest stable orbit, the bottom of the dimensional cascade.")
print(" * SO THE BRIDGE (orbit-b→F₄, receipt 36) IS the matter tetrahedron trapped at the critical gap, lifting to")
print("   the octonion ISCO. The co-action (Sym²(F) direction transport) is the continued jitterbug/Kerr transformation")
print("   carrying the photon (fold critical point) down the compression cascade to the trapped matter at J₃(𝕆). The")
print("   all-ℓ closure (receipt 36) + this geometry: the lift's hard half is the photon→matter transformation itself.")
print("=" * 92)
