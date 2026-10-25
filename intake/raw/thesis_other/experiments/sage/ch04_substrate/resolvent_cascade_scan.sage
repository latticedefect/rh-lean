#!/usr/bin/env sage
"""
Resolvent at each cascade rung and GP node.

Does alpha naturally live at 167? What happens at the pentagonal closures?
The coupling "runs" with the cascade — each rung has its own Banach fixed
point. Where does the fixed point match CODATA?
"""

primes_to_test = [23, 67, 107, 137, 167, 191, 199, 251, 383, 461, 499, 677]
labels = {
    23: 'T_2 seed', 67: 'T_3 spacetime', 107: 'T_4 electron',
    137: 'FPI backbone', 167: 'T_5 vacuum',
    191: 'tunnel', 199: 'tunnel', 251: 'GP(4)',
    383: 'tunnel', 461: 'tunnel', 499: 'tunnel', 677: 'GP(-6)'
}

CODATA = 137.035999084

print(f"{'p':>5} {'dim':>4} {'type':>15} {'resolvent':>12} {'fixed_pt':>16} {'vs CODATA':>12}")
print("-" * 75)

for p in primes_to_test:
    try:
        B = BrandtModule(p)
        d = B.dimension()
        T2 = B.hecke_matrix(2)

        # Banach iteration: beta = 137 + Tr[B(beta*I - B)^{-1}]
        beta_n = RealField(200)(137.0)
        for i in range(15):
            B_rr = matrix(RealField(200), T2)
            I_rr = matrix.identity(RealField(200), d)
            try:
                res = (B_rr * (beta_n * I_rr - B_rr).inverse()).trace()
            except:
                break
            beta_new = RealField(200)(137) + res
            if abs(float(beta_new - beta_n)) < 1e-20:
                break
            beta_n = beta_new

        fp = float(beta_n)
        resolvent = float(res)
        delta = fp - CODATA
        label = labels.get(p, '')
        print(f"{p:>5} {d:>4} {label:>15} {resolvent:>12.6f} {fp:>16.9f} {delta:>+12.6f}")
    except Exception as e:
        print(f"{p:>5} ERROR: {e}")

print(f"\n{'':>5} {'':>4} {'CODATA':>15} {'':>12} {CODATA:>16.9f}")

print("\nDONE")
