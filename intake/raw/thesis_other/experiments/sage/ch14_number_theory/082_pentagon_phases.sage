#!/usr/bin/env sage
# =============================================================================
# 082: THE PENTAGON PHASES OF THE MATTER BLOCK — exact algebra, asserted
# on the actual B₂(167); the Sato–Tate complement recorded; the
# transcendental-closure stations (π, e, φ) anchored for the
# conjunction spec.
#
# THE THEOREM (sitting in receipt 001's charpoly, stated in this
# language for the first time): the orbit-a factor T² + T − 1 of
# charpoly(B₂(167)) is THE MINIMAL POLYNOMIAL OF 2cos(2π/5); its roots
# {1/φ, −φ} are exactly {ζ₅ + ζ₅⁻¹, ζ₅² + ζ₅⁻²} — the trace pair of
# the primitive FIFTH ROOTS OF UNITY. The matter block of the vacuum
# operator carries the pentagon's Euler phases as exact algebra:
# e^{2πi/5} ↦ the golden pair. 5 = S = the ramified prime of ℚ(√5) =
# the POLYNOMIAL discriminant of T²+T−1 (NOT to be conflated with
# Hashimoto's |t²−4q| = |1−8| = 7 = b — two different discriminants,
# both load-bearing, different objects). The π/5 phase step of old ch4
# (the 429-closure's pentagon step, φ = 2cos(π/5)) is this structure's
# shadow — note the two golden polynomials: T²+T−1 (5th roots' traces:
# {1/φ, −φ} = orbit-a) and T²−T−1 (10th roots' traces: {φ, −1/φ}).
#
# THE SATO–TATE COMPLEMENT (the precision guard): the pentagon gold
# lives in the BARE adjacency eigenvalue (q-free root-of-unity trace),
# NOT in the Satake clock angle: a = 2√2·cosθ gives θ(orbit-a) ≈ 77.3°,
# generic — and 045 verified the aggregate cuspidal clocks
# Sato–Tate-equidistribute (q-Plancherel at sup-dev 0.045): the generic
# clocks FILL the circle. The special π-rational closures live in the
# eigenvalue algebra and the closure counts: 2π/3 (color), 2π/12
# (jitterbug/Z_A), π/2 (the metaplectic quarter, 071b), π/5 (pentagon/
# golden, ch4's 429-step). Both statements true, on different dials.
#
# THE STATIONS (for the conjunction spec; receipt anchors only, no new
# claims): π = the reflection/closure constant (Γ(s)Γ(1−s) = π/sin πs,
# 054/165; 072's α = 1/π); e = the dilation dictionary (the exp map
# between flip count and scale; γ as the EM boundary constant, Thm
# 19.1's −(h/4)G family); φ = the unit phase (2cos(2π/5), the
# quasicrystal's order parameter, the minimal regulator 044/069a) —
# meeting on |u| = 1/√q ⟺ Re = ½. §15.7's sentence holds the frame:
# RH = the prime quasicrystal has perfect long-range order — the order
# φ governs.
# =============================================================================
import json, os
OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("082: THE PENTAGON PHASES — exact, on the actual B2(167)")
print("="*74)

# ---- the actual operator (receipt 001's construction) ------------------------
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
R = cp.parent()
T = R.gen()
fa = cp.factor()
print("\ncharpoly factors: %s" % [str(f[0]) for f in fa])
golden = T**2 + T - 1
assert any(f[0] == golden for f in fa), "T^2+T-1 not in charpoly!"
print("orbit-a factor T^2 + T - 1 present in charpoly(B2(167)). [receipt 001]")

# ---- the pentagon identity chain (exact) -------------------------------------
z5 = QQbar.zeta(5)
t1 = z5 + z5**(-1)            # 2cos(2 pi/5)
t2 = z5**2 + z5**(-2)         # 2cos(4 pi/5)
phi = (1 + AA(5).sqrt())/2
assert t1.minpoly() == QQ['x']([- 1, 1, 1])   # x^2 + x - 1
assert AA(t1) == 1/phi and AA(t2) == -phi
print("\n2cos(2pi/5) = 1/phi, 2cos(4pi/5) = -phi (exact, QQbar/AA);")
print("minpoly(2cos(2pi/5)) = T^2 + T - 1 = the orbit-a factor. THEOREM:")
print("the matter block's eigenvalues ARE the primitive 5th roots' traces")
print("— the pentagon's Euler phases, exact in the vacuum operator.")
# the unit property and the two discriminants
assert t1*t2 == -1                      # the golden pair is a UNIT pair
assert golden.discriminant() == 5      # polynomial disc = 5 = ramified prime
assert (1 - 4*2) == -7                  # Hashimoto t^2 - 4q = -7 (|.| = b)
print("unit pair: (1/phi)(-phi) = -1; poly disc = 5 = S = disc Q(sqrt5);")
print("Hashimoto t^2-4q = -7 (b = 7) — DIFFERENT discriminant, both exact.")
# the second golden polynomial (the 10th-roots' traces) for the record
z10 = QQbar.zeta(10)
s1 = z10 + z10**(-1)
assert s1.minpoly() == QQ['x']([-1, -1, 1])   # x^2 - x - 1
assert AA(s1) == phi
print("2cos(pi/5) = phi with minpoly T^2 - T - 1 (the 10th roots' traces)")
print("— ch4's pi/5 phase step; orbit-a carries the 5th-root pair.")

# ---- the Sato–Tate complement (the precision guard) --------------------------
a1 = AA(t1)
import math
theta = math.acos(float(a1)/(2*math.sqrt(2)))
print("\nSatake angle of orbit-a at q = 2: theta = %.6f rad = %.3f deg"
      % (theta, theta*180/math.pi))
print("(generic — the gold is in the BARE eigenvalue, not the clock angle;")
print(" 045: the aggregate clocks Sato–Tate-equidistribute, sup-dev 0.045.)")
print("""
SPECIAL pi-RATIONAL CLOSURES (recorded, receipt-anchored): 2pi/3 color
(the 6pi braid), 2pi/12 jitterbug (Z_A), pi/2 metaplectic quarter
(071b's lam = u^2 double cover), pi/5 pentagon (ch4's 429-step; this
receipt's exact algebra). THE STATIONS on |u| = 1/sqrt(q) <=> Re = 1/2:
pi = reflection/closure (054/165; 072's 1/pi), e = dilation (the exp
map; gamma via Thm 19.1's EM family), phi = THE UNIT PHASE (2cos(2pi/5),
the quasicrystal's order parameter, minimal regulator 044/069a).
RH = the prime quasicrystal has perfect long-range order (§15.7) —
the order phi governs, now with phi's pentagon identity exact in the
operator itself.""")
json.dump(dict(orbit_a_factor="T^2+T-1", minpoly_2cos2pi5="T^2+T-1",
               roots=["1/phi", "-phi"], unit_product=-1.0,
               poly_disc=5.0, hashimoto=-7.0,
               satake_angle_deg=float(theta*180/math.pi)),
          open(os.path.join(OUT, "082_pentagon_phases.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/082_pentagon_phases.json]")
