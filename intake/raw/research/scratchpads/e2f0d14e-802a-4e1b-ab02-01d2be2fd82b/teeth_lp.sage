# LP: min sigma0 at fixed floor df, floor cancellation kf, count slope c (corners of the affine pieces).
def solve(kf, c, df):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, Pm, h = [v[k] for k in "s lx ly ell b P Pm h".split()]
    z0 = QQ(1)/6
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(s >= 1 - z0*h + b/12 + P + Pm)
    p.add_constraint(2*P >= lx + ly - 1); p.add_constraint(8*Pm >= 1 + ell - 2*(lx + ly))
    p.add_constraint(h*(QQ(17)/50 - z0) <= ly/2); p.add_constraint(ly >= 11*b/6); p.add_constraint(37*ell >= 7*h)
    def E(d, q, R, kap):
        return (1 + d)/2*(1 - ly) - (1 - d)/2*ell - s - (d/2 - q)*ell + h*(kap*R + d/2 - z0)
    for q in (0, df/2): p.add_constraint(E(df, q, 1, kf) <= 0)
    knots = sorted(set([df, min(max(df, 1/c), QQ(5)/6), QQ(5)/6]))
    for d in knots:
        R = max(0, 1 - c*d)
        for q in (0, d/2): p.add_constraint(E(d, q, R, 1) <= 0)
    p.set_objective(s)
    return QQ(p.solve())
df = QQ(1)/5
for kf, c, lab in [(QQ(1)/2, 2, "both inputs"), (QQ(1)/2, 1, "floor cancellation, DH counts"), (1, 2, "counts c=2, no floor cancellation"), (1, 1, "neither")]:
    val = solve(kf, c, df)
    print(f"{lab:38s} min sigma0 = {val} = {float(val):.5f}")
