#!/usr/bin/env sage
"""
Resolvent scan INCLUDING the lepton levels {197, 263, 349}.

These are NOT golden-phi primes (the golden factor doesn't divide
their charpolys). They're the DEFECT levels — the particles.

What does the resolvent look like at the particle levels vs the
cascade/vacuum levels?
"""

primes_to_test = [
    (23, 'cascade T_2'),
    (67, 'cascade T_3'),
    (107, 'cascade T_4 (n_e depth)'),
    (137, 'FPI backbone'),
    (167, 'cascade T_5 VACUUM'),
    (191, 'tunnel'),
    (197, 'ELECTRON'),
    (199, 'tunnel'),
    (251, 'GP(4)'),
    (263, 'MUON'),
    (349, 'TAU'),
    (383, 'tunnel (nc*beta0)'),
    (431, 'NB6=144 twin'),
    (677, 'GP(-6)'),
]

CODATA = 137.035999084

print(f"{'p':>5} {'dim':>4} {'type':>25} {'resolvent':>12} {'fixed_pt':>16} {'vs CODATA':>12} {'golden?':>8}")
print("-" * 95)

for p, label in primes_to_test:
    try:
        B = BrandtModule(p)
        d = B.dimension()
        T2 = B.hecke_matrix(2)

        # Check golden factor
        cp = T2.charpoly()
        R = cp.parent(); x = R.gen()
        golden = x^2 + x - 1
        _, remainder = cp.quo_rem(golden)
        has_golden = (remainder == 0)

        # Banach iteration
        beta_n = RealField(200)(137.0)
        res_val = RealField(200)(0)
        for i in range(15):
            B_rr = matrix(RealField(200), T2)
            I_rr = matrix.identity(RealField(200), d)
            try:
                res_val = (B_rr * (beta_n * I_rr - B_rr).inverse()).trace()
            except:
                break
            beta_new = RealField(200)(137) + res_val
            if abs(float(beta_new - beta_n)) < 1e-20:
                break
            beta_n = beta_new

        fp = float(beta_n)
        resolvent = float(res_val)
        delta = fp - CODATA
        golden_str = "YES" if has_golden else "no"
        print(f"{p:>5} {d:>4} {label:>25} {resolvent:>12.6f} {fp:>16.9f} {delta:>+12.6f} {golden_str:>8}")
    except Exception as e:
        print(f"{p:>5} ERROR: {e}")

print(f"\n{'':>5} {'':>4} {'CODATA':>25} {'':>12} {CODATA:>16.9f}")

# Also check 431 (the NB6=144 twin from receipt 052)
print("\n=== NB6 CHECK AT 431 ===")
B431 = BrandtModule(431)
T2_431 = B431.hecke_matrix(2)
d431 = B431.dimension()
I431 = matrix.identity(d431)
p0=I431; p1=T2_431
p2=T2_431*p1-2*p0; p3=T2_431*p2-2*p1
p4=T2_431*p3-2*p2; p5=T2_431*p4-2*p3
p6=T2_431*p5-2*p4
nb6_431 = int(p6.trace())
cp431 = T2_431.charpoly()
_, r431 = cp431.quo_rem(golden)
print(f"  dim B_2(431) = {d431}")
print(f"  NB_6(431) = {nb6_431}")
print(f"  Golden divides? {r431 == 0}")

print("\nDONE")
