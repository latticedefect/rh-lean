def solve(zc, kf, c, df, z0=QQ(1)/6, drop=(), pen=QQ(1)/2, mk=QQ(1)/8, floor_half=True):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, Pm, h = [v[k] for k in "s lx ly ell b P Pm h".split()]
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(1 - z0*h + b/12 + P + Pm <= s)
    if "penalty" not in drop: p.add_constraint(pen*(lx + ly - 1) <= P)
    if "marked" not in drop: p.add_constraint(mk*(1 + ell - 2*(lx + ly)) <= Pm)
    if "small" not in drop: p.add_constraint(h*(zc - z0) <= ly/2)
    if "gram" not in drop: p.add_constraint(11*b/6 <= ly)
    if "supply" not in drop: p.add_constraint(7*h <= 37*ell)
    E = lambda d, R, k: (1+d)/2*(1-ly) - (1-d)/2*ell - s + h*(k*R + d/2 - z0)
    if "floor" not in drop: p.add_constraint(E(df, 1, kf) <= 0)
    ds = {df, QQ(5)/6}
    if c is not None and df <= 1/c <= QQ(5)/6: ds.add(1/c)
    if "bins" not in drop:
        for d in ds:
            R = 0 if c is None else max(0, 1 - c*d)
            p.add_constraint(E(d, R, 1) <= 0)
    if floor_half: p.add_constraint(s >= QQ(1)/2)
    p.set_objective(s)
    try:
        val = p.solve(); sol = p.get_values(v)
        return QQ(val), {k: QQ(sol[k]) for k in "lx ly ell b P Pm h".split()}
    except Exception:
        return None, None
dfs = [QQ(1)/100, QQ(1)/20, QQ(1)/10, QQ(1)/5, QQ(1)/4, QQ(1)/3]
def best(**kw):
    rs = [(solve(df=df, **kw), df) for df in dfs]
    rs = [(r[0], r[1], df) for r, df in rs if r[0] is not None]
    return min(rs, key=lambda t: t[0]) if rs else (None, None, None)
zc = QQ(7)/40
val, sol, df = best(zc=zc, kf=QQ(1)/2, c=2)
print("teeth at 7/40:", val, float(val), "df", df, sol)
lx, ly, ell, b, P, Pm, h = [sol[k] for k in "lx ly ell b P Pm h".split()]
s = val; z0 = QQ(1)/6
print("slacks: low", s - (1 - z0*h + b/12 + P + Pm), " penalty", P - (lx+ly-1)/2, " marked", Pm - (1+ell-2*(lx+ly))/8,
      " small", ly/2 - h*(zc - z0), " gram", ly - 11*b/6, " supply", 37*ell - 7*h)
E = lambda d, R, k: (1+d)/2*(1-ly) - (1-d)/2*ell - s + h*(k*R + d/2 - z0)
print("bins E:", [(d, E(d, max(0,1-2*d), 1)) for d in [df, QQ(1)/2, QQ(5)/6]], " floor E:", E(df, 1, QQ(1)/2))
print("\ndrop one constraint at a time (teeth inputs, z_c = 7/40):")
for d in ["penalty", "marked", "small", "gram", "supply", "floor", "bins"]:
    v, so, f = best(zc=zc, kf=QQ(1)/2, c=2, drop=(d,))
    print(f"  drop {d:8s}: {v} = {float(v):.4f}" if v is not None else f"  drop {d}: infeasible/unbounded")
print("\nmarked-moment coefficient (OpenAI 1/8) moved, teeth inputs, z_c = 7/40:")
for mk in [QQ(1)/8, QQ(1)/12, QQ(1)/16, QQ(1)/24, 0]:
    v = best(zc=zc, kf=QQ(1)/2, c=2, mk=mk)[0]; print(f"  mk = {mk}: {v} = {float(v):.4f}")
print("\npenalty coefficient moved, teeth inputs, z_c = 7/40:")
for pen in [QQ(1)/2, QQ(3)/8, QQ(1)/4]:
    v = best(zc=zc, kf=QQ(1)/2, c=2, pen=pen)[0]; print(f"  pen = {pen}: {v} = {float(v):.4f}")
