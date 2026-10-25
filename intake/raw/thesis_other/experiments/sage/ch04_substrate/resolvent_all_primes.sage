#!/usr/bin/env sage
"""
Resolvent at EVERY prime from 11 to 700.
No cherry picking. All of them.
"""

CODATA = 137.035999084

print(f"{'p':>5} {'dim':>4} {'resolvent':>12} {'fixed_pt':>16} {'vs CODATA':>12} {'golden':>7} {'note':>20}")
print("-" * 90)

framework_levels = {167: 'VACUUM', 197: 'ELECTRON', 263: 'MUON', 349: 'TAU'}

R_prec = RealField(200)

for p in prime_range(11, 700):
    try:
        B = BrandtModule(p)
        d = B.dimension()
        T2 = B.hecke_matrix(2)

        cp = T2.charpoly()
        Rp = cp.parent(); x = Rp.gen()
        golden = x^2 + x - 1
        _, remainder = cp.quo_rem(golden)
        has_golden = (remainder == 0)

        beta_n = R_prec(137.0)
        res_val = R_prec(0)
        for i in range(15):
            B_rr = matrix(R_prec, T2)
            I_rr = matrix.identity(R_prec, d)
            try:
                res_val = (B_rr * (beta_n * I_rr - B_rr).inverse()).trace()
            except:
                break
            beta_new = R_prec(137) + res_val
            if abs(float(beta_new - beta_n)) < 1e-20:
                break
            beta_n = beta_new

        fp = float(beta_n)
        resolvent = float(res_val)
        delta = fp - CODATA
        golden_str = "YES" if has_golden else ""
        note = framework_levels.get(int(p), '')
        print(f"{p:>5} {d:>4} {resolvent:>12.6f} {fp:>16.9f} {delta:>+12.6f} {golden_str:>7} {note:>20}")
    except:
        pass

print(f"\n{'':>5} {'':>4} {'':>12} {CODATA:>16.9f} {'CODATA':>12}")
print("\nDONE")
