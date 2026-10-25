# Exact LP for TeethFit's full binned system (Bridge/TeethFit.lean) with the small-row contour z_c as a parameter.
# highE(d, q=d/2, R, kappa) = (1+d)/2 (1-ly) - (1-d)/2 ell - s + h (kappa R + d/2 - 1/6)
def solve(zc, kf, c, df, z0=QQ(1)/6):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, Pm, h = [v[k] for k in "s lx ly ell b P Pm h".split()]
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(1 - z0*h + b/12 + P + Pm <= s)
    p.add_constraint((lx + ly - 1)/2 <= P)
    p.add_constraint((1 + ell - 2*(lx + ly))/8 <= Pm)
    p.add_constraint(h*(zc - z0) <= ly/2)
    p.add_constraint(11*b/6 <= ly)
    p.add_constraint(7*h <= 37*ell)
    E = lambda d, R, k: (1+d)/2*(1-ly) - (1-d)/2*ell - s + h*(k*R + d/2 - z0)
    p.add_constraint(E(df, 1, kf) <= 0)
    ds = {df, QQ(5)/6}
    if c is not None and df <= 1/c <= QQ(5)/6: ds.add(1/c)
    for d in ds:
        R = 0 if c is None else max(0, 1 - c*d)
        p.add_constraint(E(d, R, 1) <= 0)
    p.add_constraint(s >= QQ(1)/2)
    p.set_objective(s)
    val = p.solve(); sol = p.get_values(v)
    return QQ(val), {k: QQ(sol[k]) for k in "lx ly ell b P Pm h".split()}
dfs = [QQ(1)/100, QQ(1)/50, QQ(1)/20, QQ(1)/10, QQ(1)/5, QQ(1)/4, QQ(1)/3]
inputs = [("OpenAI-like (kf=1, c=1)", 1, 1), ("floor only (kf=1/2, c=1)", QQ(1)/2, 1), ("counts only (kf=1, c=2)", 1, 2),
          ("both teeth (kf=1/2, c=2)", QQ(1)/2, 2), ("teeth, c=3", QQ(1)/2, 3), ("kf=1/2, no rows above floor", QQ(1)/2, None),
          ("kf=1/3, c=2", QQ(1)/3, 2)]
for zc in [QQ(17)/50, QQ(7)/40]:
    print(f"== small-row contour z_c = {zc}")
    for name, kf, c in inputs:
        best = min((solve(zc, kf, c, df) + (df,) for df in dfs), key=lambda t: t[0])
        val, sol, df = best
        print(f"  {name:32s} min sigma0 = {str(val):>12s} = {float(val):.4f}  (df={df}, h={sol['h']}, ly={sol['ly']}, ell={sol['ell']})")
