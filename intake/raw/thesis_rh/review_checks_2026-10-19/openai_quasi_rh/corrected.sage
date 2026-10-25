# Same binned system as teeth_contour.sage, with the row-norm loss of OpenAI eq. (5.3)-(5.4):
#   energy <= M' + (1 + l' + 2 z_a - 2 M')/4, z_a <= l'  ==>  Pm >= (1 + mk3*ell - 2M)/8  (mk3 = 3 paper, 1 old design)
def solve(zc, kf, c, df, mk3=3, z0=QQ(1)/6, binned=True, kappa=None):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, Pm, h = [v[k] for k in "s lx ly ell b P Pm h".split()]
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(1 - z0*h + b/12 + P + Pm <= s)
    p.add_constraint((lx + ly - 1)/2 <= P)
    p.add_constraint((1 + mk3*ell - 2*(lx + ly))/8 <= Pm)
    p.add_constraint(h*(zc - z0) <= ly/2)
    p.add_constraint(11*b/6 <= ly)
    p.add_constraint(7*h <= 37*ell)
    E = lambda d, R, k: (1+d)/2*(1-ly) - (1-d)/2*ell - s + h*(k*R + d/2 - z0)
    if binned:
        p.add_constraint(E(df, 1, kf) <= 0)
        ds = {df, QQ(5)/6}
        if c is not None and df <= 1/c <= QQ(5)/6: ds.add(1/c)
        for d in ds:
            R = 0 if c is None else max(0, 1 - c*d)
            p.add_constraint(E(d, R, 1) <= 0)
    elif kappa is not None:
        p.add_constraint(E(0, 1, kappa) <= 0)
    p.add_constraint(s >= QQ(1)/2)
    p.set_objective(s)
    val = p.solve(); sol = p.get_values(v)
    return QQ(val), {k: QQ(sol[k]) for k in "lx ly ell b P Pm h".split()}
dfs = [QQ(1)/100, QQ(1)/20, QQ(1)/10, QQ(1)/5, QQ(1)/4, QQ(1)/3]
def best(**kw):
    return min(((solve(df=df, **kw)) + (df,) for df in dfs), key=lambda t: t[0])
print("Sanity, OpenAI geometry lx=17/48 ly=23/48 ell=1/6 b=1/8 h=13/16: low side =",
      1 - QQ(13)/96 + QQ(1)/96 + max(0,(QQ(5)/6-1)/2) + max(0,(1+3*QQ(1)/6-2*QQ(5)/6)/8))
for zc in [QQ(17)/50, QQ(7)/40]:
    print(f"== z_c = {zc}")
    for name, kf, c in [("OpenAI-like (1, 1)", 1, 1), ("floor only (1/2, 1)", QQ(1)/2, 1), ("counts only (1, 2)", 1, 2),
                        ("both teeth (1/2, 2)", QQ(1)/2, 2), ("perfect (0, no rows)", 0, None)]:
        v_old = best(zc=zc, kf=kf, c=c, mk3=1)[0]
        v_new, sol, df = best(zc=zc, kf=kf, c=c, mk3=3)
        print(f"  {name:22s} old term {float(v_old):.4f}   paper term {str(v_new):>10s} = {float(v_new):.4f}  (ell={sol['ell']}, M={sol['lx']+sol['ly']}, h={sol['h']})")
    for k in [1, QQ(5)/6, QQ(1)/2, 0]:
        print(f"  floor-bin model kappa={k}: paper term {float(solve(zc, 0, None, 0, mk3=3, binned=False, kappa=k)[0]):.4f}")
