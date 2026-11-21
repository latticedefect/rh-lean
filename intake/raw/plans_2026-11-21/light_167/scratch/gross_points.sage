# Quick test (Tom 2026-11-21: "that's why 167 is so special its light moving through teh lattice the first jump between the
# quasi crystal", "and why we can oberve the it its calcenced our the other cyclces", "it should already be done the untested").
# At a prime level p = 3 mod 4, the CM points of discriminant -p on the Brandt classes: for each class (left order O_i of a
# right ideal of the maximal order of B_{p,inf}), r_i = number of b in Gross's ternary lattice S_i = {2x - tr x : x in O_i}
# with nrd(b) = p (each is an optimal embedding of Z[(1+sqrt(-p))/2], up to sign); f(i) = r_i / |O_i^x| (CM points on class
# i, with stabilisers). Reported: h(-p), the classes, how many classes the points light, sum f against h(-p), and the share of
# f left after the Eisenstein (constant) part is cancelled in the mass inner product (mu_i = 1/|O_i^x|).
def norm_form(vecs):
    n = len(vecs)
    H = matrix(ZZ, n, n, lambda a, b: (vecs[a] + vecs[b]).reduced_norm() - vecs[a].reduced_norm() - vecs[b].reduced_norm()
               if a != b else 2 * vecs[a].reduced_norm())
    return QuadraticForm(ZZ, H)

def gross_basis(O):
    A = O.quaternion_algebra()
    gens = [2 * x - x.reduced_trace() for x in O.basis()]
    M = matrix(QQ, [list(g.coefficient_tuple())[1:] for g in gens])   # trace-zero part: i, j, k coordinates
    d = M.denominator()
    Hn = (d * M).change_ring(ZZ).echelon_form()
    rows = [r / d for r in Hn.rows() if r != 0]
    i, j, k = A.gens()[0], A.gens()[1], A.gens()[0] * A.gens()[1]
    return [r[0] * i + r[1] * j + r[2] * k for r in rows]

print('p  h(-p)  classes  lit  sum_f  cusp_share')
for p in [p for p in prime_range(100, 420) if p % 4 == 3]:
    B = BrandtModule(p)
    ideals = B.right_ideals()
    rs, us = [], []
    for I in ideals:
        O = I.left_order()
        units = norm_form(list(O.basis())).representation_number_list(2)[1]
        S = gross_basis(O)
        r = norm_form(S).representation_number_list(p + 1)[p]
        rs.append(r); us.append(units)
    f = [rs[a] / us[a] for a in range(len(rs))]
    mu = [1 / u for u in us]
    mass = sum(mu)
    mean = sum(mu[a] * f[a] for a in range(len(f))) / mass
    tot = sum(mu[a] * f[a] ** 2 for a in range(len(f)))
    cusp = sum(mu[a] * (f[a] - mean) ** 2 for a in range(len(f)))
    lit = sum(1 for r in rs if r > 0)
    print(p, QuadraticField(-p).class_number(), len(ideals), lit, sum(f), RR(cusp / tot).n(digits=4))
