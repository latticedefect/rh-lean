#!/usr/bin/env sage
# =============================================================================
# 115 (Tom's reading of the 114 data, anchored exact): the archimedean (3,4,5)
# is CONVERSION + SELECTION. SPIN (4=q^2, even, 1/4) -> COLOR (3, odd, 3/4) is
# a CONVERSION = the exact metaplectic sech doublet (054): excess spin shed
# into color (the collapse ledger). GOLDEN (5) is the geometric SELECTION,
# necessary because you cannot tile 3D with hexagons (6-fold) -> the
# quasicrystalline golden 5-fold is forced (crystallographic restriction);
# it appears as the CONDUCTOR 5, not a measure-index.
#
# REGISTERED (anchors for Tom's reading, exact):
#   A-1 (the conversion kernel): Re psi(1/4+iy) - Re psi(3/4+iy) = -pi sech(2 pi y)
#       (054) — the SPIN(1/4)->COLOR(3/4) transfer is this sech; the even/odd
#       metaplectic doublet IS the spin->color conversion.
#   A-2 (the selection is crystallographic): rotational orders that tile
#       periodically in 2D/3D are {1,2,3,4,6} (crystallographic restriction);
#       5-fold is FORBIDDEN periodic -> quasicrystal -> golden phi=2cos(pi/5).
#       The 6-fold (color, |Aut(j=0)|=6) is the 2D close-pack; 3D forces the
#       golden 5. So GOLDEN = the necessary selection (conductor 5 = disc Q(sqrt5)).
#   A-3 (the (3,4,5) closes conversion into selection): 3^2 + 4^2 = 5^2 =
#       color^2 + spin^2 = golden^2 — the converted pair (spin/color) closes
#       into the selected golden.
# Tier: A-1 exact (mpmath, the 054 identity); A-2 the crystallographic
# restriction (theorem) + phi = 2cos(pi/5) exact; A-3 exact arithmetic; the
# conversion/selection reading is Tom's physics on the verified anchors.
# =============================================================================
import functools, os, json
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, psi, pi as MPPI, sech, cos, sqrt, fabs
OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.dps = 30
print("="*72)
print("115: CONVERSION + SELECTION — spin->color = the sech doublet; golden")
print("     = the crystallographic selection (can't tile 3D with hexagons)")
print("="*72)

# A-1: the spin(1/4) -> color(3/4) conversion kernel = -pi sech(2 pi y)
print("\n[A-1] SPIN(1/4) -> COLOR(3/4) conversion = the metaplectic sech (054):")
print("   Re psi(1/4+iy) - Re psi(3/4+iy)  vs  -pi sech(2 pi y):")
ok1 = True
for y in [mpf('0.2'), mpf('0.5'), mpf('1.0'), mpf('1.7')]:
    lhs = (psi(0, mpf(1)/4 + 1j*y) - psi(0, mpf(3)/4 + 1j*y)).real
    rhs = -MPPI*sech(2*MPPI*y)
    d = float(fabs(lhs - rhs))
    ok1 &= d < 1e-25
    print("   y=%.1f   %s   %s   dev %.1e"
          % (float(y), mp.nstr(lhs, 12), mp.nstr(rhs, 12), d))
print("   [A-1 %s] the spin->color transfer IS the sech (excess spin -> color,"
      % ("EXACT" if ok1 else "CHECK"))
print("    the collapse ledger; the even/odd 1/4-3/4 doublet = the conversion).")

# A-2: the crystallographic selection — 5 forbidden periodic -> golden
print("\n[A-2] GOLDEN = the geometric selection (crystallographic restriction):")
print("   periodic rotational orders (2D/3D crystals): {1,2,3,4,6} allowed;")
print("   5-fold FORBIDDEN -> quasicrystal. 6-fold (color, |Aut(j=0)|=6) is the")
print("   2D close-pack; 3D cannot tile with hexagons -> the golden 5 is forced.")
phi = (1 + sqrt(5))/2
g = 2*cos(MPPI/5)
print("   phi = (1+sqrt5)/2 = %s ; 2 cos(pi/5) = %s ; equal: %s"
      % (mp.nstr(phi, 15), mp.nstr(g, 15), float(fabs(phi-g)) < 1e-25))
print("   => golden = conductor 5 = disc Q(sqrt5) = the selected arithmetic")
print("      (the SELECTION, not a measure-index — 114's data: 5 is the cond).")

# A-3: the (3,4,5) closes conversion into selection
print("\n[A-3] the (3,4,5) closes: color^2 + spin^2 = golden^2 (conversion -> selection):")
print("   3^2 + 4^2 = %d = 5^2 ; (color=3, odd 3/4) (spin=4=q^2, even 1/4)"
      % (3**2 + 4**2))
print("   (golden=5, conductor) — the converted spin/color pair closes into")
print("   the geometrically-selected golden. The metaplectic doublet (conversion)")
print("   and the crystallographic selection are the two halves of (3,4,5).")

print("""
[SEAL — Tom's reading, anchored] The archimedean (3,4,5) (114's data) is
CONVERSION + SELECTION: SPIN(4=q^2, even, 1/4) converts to COLOR(3, odd,
3/4) via the exact metaplectic sech doublet (A-1, 054) — excess spin
shed into color, the collapse ledger; and GOLDEN(5) is the geometric
SELECTION, necessary because 3D cannot tile with hexagons (6-fold) so
the quasicrystalline golden 5-fold is forced (A-2), appearing as the
conductor 5 = disc Q(sqrt5). 3^2+4^2=5^2 closes the converted pair into
the selected golden. The data led here, not a prior: color is the odd
metaplectic partner (the conversion), golden is the crystallographic
selection — both forced, neither chosen.""")

json.dump(dict(sech_conversion_exact=bool(ok1),
               phi_eq_2cospi5=bool(float(fabs(phi-g)) < 1e-25)),
          open(os.path.join(OUT, "115_conversion_selection.json"), "w"),
          indent=1, default=str)
print("[JSON -> _out/115_conversion_selection.json]")
