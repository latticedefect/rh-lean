for kap in [1, 5/6, 1/2, 0]:
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s0, lx, ly, ell, b, P, h = [v[n] for n in ['s0','lx','ly','ell','b','P','h']]
    z0, zc = QQ(1)/6, QQ(17)/50
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(1 - z0*h + b/12 + P <= s0); p.add_constraint((lx + ly - 1)/2 <= P)
    p.add_constraint((1 - ly - ell)/2 + h*(QQ(kap) - z0) <= s0); p.add_constraint(h*(zc - z0) <= ly/2)
    p.add_constraint(11*b/6 <= ly); p.add_constraint(7*h <= 37*ell)
    p.set_objective(s0); val = p.solve(); vals = p.get_values(v)
    print("kappa", kap, "floor", val, float(val), {k: vals[k] for k in vals})
