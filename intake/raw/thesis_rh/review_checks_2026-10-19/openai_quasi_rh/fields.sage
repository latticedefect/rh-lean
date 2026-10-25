load("corrected.sage")
# theta gain z0 = 1/n for n-th power residue symbols (OpenAI: sextic, n = 6, over Q(zeta_3)).
# Cubic Gauss-sum bias generalises (Kubota-Patterson first moment X^{1/2+1/n'}) -- reported, not used in the low side.
cases = [("n=120: Q(zeta_120) carries sqrt2, sqrt3, sqrt5", 120), ("n=24: Q(zeta_24) carries sqrt2, sqrt3", 24),
         ("n=10: Q(zeta_5) golden sqrt5", 10), ("n=8: Q(zeta_8) sqrt2", 8), ("n=6: Q(zeta_3) OpenAI (sqrt3)", 6),
         ("n=4: Q(i)", 4), ("n=3: Q(zeta_3) cubic", 3), ("n=2: Q quadratic", 2)]
print("low-side wall (paper row-norm term), floor-bin model with perfect high side (kappa = 0):")
for name, n in cases:
    z0 = QQ(1)/n
    zc = max(QQ(17)/50, z0)
    v = solve(zc, 0, None, 0, mk3=3, z0=z0, binned=False, kappa=0)[0]
    print(f"  {name:50s} z0 = 1/{n:<4d} wall = {str(v):>14s} = {float(v):.4f}")
