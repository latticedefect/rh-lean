# =============================================================================
# 45_orbita_fundamental_unit_icosian.sage
# The ring behind the golden fold (doc §4) and the Wick rotation (doc §5.2):
# ONE Galois automorphism of Z[tau] = Z[phi] (the icosian ground ring, E8 =~
# icosian ring, schmidt2026 Remark 10) underlies both.
#
# Verify, exactly in Q(sqrt5):
#  (a) orbit-a eigenvalues {1/phi, -phi} = roots of T^2+T-1 are UNITS of Z[phi]
#      (norm -1): the fundamental unit and its Galois conjugate.
#  (b) sigma: sqrt5 -> -sqrt5 swaps the orbit-a pair 1/phi <-> -phi  (= Wick, §5.2).
#  (c) the SAME sigma swaps the golden-fold shells 6+2sqrt5 <-> 6-2sqrt5
#      (Ch4 §4.5.6 / sage 56), with field norm (6+2sqrt5)(6-2sqrt5)=16=sigma_1^2.
#  (d) orbit-a really is the char-poly factor of B_2(167) (BrandtModule).
#
# DATE: 2026-07-01
# =============================================================================

from sage.all import *
import json, os

K = QuadraticField(5, 'r5'); r5 = K.gen()
phi = (1 + r5)/2
inv_phi = phi - 1                 # 1/phi = (sqrt5 - 1)/2
sigma = K.hom([-r5])              # Galois sqrt5 -> -sqrt5  (the Wick rotation)

checks = {}

# (a) orbit-a roots of T^2+T-1 ; units of Z[phi]
T = polygen(K, 'T')
orbita_poly = T**2 + T - 1
roots = [r for r, _ in orbita_poly.roots()]
r_small = inv_phi            #  0.618...
r_large = -phi               # -1.618...
checks['orbita_roots_are_{1/phi,-phi}'] = bool(set(roots) == {r_small, r_large})
checks['1/phi_is_unit_norm_-1'] = bool(inv_phi.norm() == -1)
checks['-phi_is_unit_norm_-1']  = bool((-phi).norm() == -1)
print("orbit-a roots of T^2+T-1 :", roots)
print("  1/phi norm =", inv_phi.norm(), "   -phi norm =", (-phi).norm(), "  (units, |N|=1)")

# (b) Galois swaps the orbit-a pair  (= Wick rotation, doc §5.2)
checks['sigma_swaps_orbita'] = bool(sigma(inv_phi) == -phi and sigma(-phi) == inv_phi)
print("  sigma(1/phi) =", sigma(inv_phi), " == -phi :", sigma(inv_phi) == -phi)
print("  sigma(-phi)  =", sigma(-phi),   " == 1/phi:", sigma(-phi)  == inv_phi)

# (c) the SAME sigma swaps the golden-fold shells (Ch4 §4.5.6 / sage 56)
shell_hi = 6 + 2*r5          # sigma_1 * phi^2   (Shell 2, golden)
shell_lo = 6 - 2*r5          # Wick conjugate    (Shell 2-bar)
checks['sigma_swaps_shells'] = bool(sigma(shell_hi) == shell_lo)
checks['shell_field_norm_16'] = bool((shell_hi * shell_lo) == 16)
print("  sigma(6+2sqrt5) =", sigma(shell_hi), " == 6-2sqrt5 :", sigma(shell_hi) == shell_lo)
print("  (6+2sqrt5)(6-2sqrt5) =", shell_hi*shell_lo, " = 16 = sigma_1^2")

# (d) orbit-a is genuinely a char-poly factor of B_2(167)
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
checks['orbita_divides_charpoly_B2_167'] = bool((cp.change_ring(QQ) % (polygen(QQ,'x')**2 + polygen(QQ,'x') - 1)) == 0)
print("\nchar-poly of B_2(167) divisible by T^2+T-1 :", checks['orbita_divides_charpoly_B2_167'])

allpass = all(checks.values())
print("\nchecks:")
for k, v in checks.items():
    print("  %-42s %s" % (k, v))
print("\nALL PASS:", allpass)
print("\nReading: orbit-a {1/phi,-phi} = fundamental unit of Z[phi] and its conjugate;")
print("one automorphism sigma (sqrt5->-sqrt5) = the Wick rotation (§5.2) = the shell swap")
print("(§4 golden fold / Ch4 §4.5.6). E8 =~ icosian ring over Z[tau] gives the fold = x tau.")

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
raw = {
    "orbita_roots": [str(x) for x in roots],
    "norms": {"1/phi": int(inv_phi.norm()), "-phi": int((-phi).norm())},
    "sigma_swaps_orbita": bool(checks['sigma_swaps_orbita']),
    "sigma_swaps_shells": bool(checks['sigma_swaps_shells']),
    "shell_field_norm": int(shell_hi*shell_lo),
    "orbita_divides_B2_167_charpoly": bool(checks['orbita_divides_charpoly_B2_167']),
    "all_pass": bool(allpass),
}
with open(os.path.join(outdir, "45_orbita_fundamental_unit_icosian.json"), "w") as f:
    json.dump(raw, f, indent=2, default=int)
print("saved -> _out/45_orbita_fundamental_unit_icosian.json")
