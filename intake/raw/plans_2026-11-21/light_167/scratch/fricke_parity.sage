# Quick test (Tom 2026-11-21: "its all even odd"): at prime level p = 3 mod 4, is the CM vector of discriminant -p (the counts
# r_i of gross_lib.sage, in the Brandt module's class order) fixed by the Fricke involution B(p) (the Brandt matrix at the
# ramified prime)? Reported: the dimensions of the even (+1) and odd (-1) sectors of B(p), and whether r B(p) = r (row action)
# or B(p) r = r (column action).
load('intake/raw/plans_2026-11-21/light_167/scratch/gross_lib.sage')
print('p h(-p) classes even odd rB=r Br=r', flush=True)
for p in [103, 107, 151, 163, 167, 191, 199, 239, 263, 311]:
    B = BrandtModule(p)
    rs = []
    for I in B.right_ideals():
        O = I.left_order()
        rs.append(norm_form(gross_basis(O)).representation_number_list(p + 1)[p])
    r = vector(QQ, rs)
    W = B.hecke_matrix(p)
    ev = (W - 1).right_kernel().dimension(); od = (W + 1).right_kernel().dimension()
    print(p, QuadraticField(-p).class_number(), len(rs), ev, od, r * W == r, W * r == r, flush=True)
