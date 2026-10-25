def solve(z0, kappa, zc, hcap=None):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, h = [v[k] for k in "s lx ly ell b P h".split()]
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(s >= 1 - z0*h + b/12 + P); p.add_constraint(2*P >= 2*lx + b - 1)
    p.add_constraint(s >= (1 - ly - ell)/2 + h*(kappa - z0))
    p.add_constraint(h*(zc - z0) <= ly/2); p.add_constraint(ly >= 11*b/6); p.add_constraint(37*ell >= 7*h)
    if hcap is not None: p.add_constraint(h <= hcap)
    p.set_objective(s); val = p.solve(); sol = p.get_values(v)
    return f"{QQ(val)} = {float(val):.4f} (h = {float(sol['h']):.3f}, l_y = {float(sol['ly']):.3f})"
for zc in [QQ(17)/50, QQ(1)/3, QQ(1)/4]:
    print(f"small-row contour z = {zc}:  kappa=1: {solve(QQ(1)/6, 1, zc)}   kappa=5/6: {solve(QQ(1)/6, QQ(5)/6, zc)}   kappa=0: {solve(QQ(1)/6, 0, zc)}")
