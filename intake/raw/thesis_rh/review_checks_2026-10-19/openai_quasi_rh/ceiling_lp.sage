# Exact LP: minimum sigma0 over the most permissive design (rescale-free, primes averaged), floor delta -> 0.
#   low:   s >= 1 - z0 h + b/12 + P,   P >= 0,  P >= (2 lx + b - 1)/2        (M = lx + ly = 2 lx + b)
#   high:  s >= (1 - ly - ell)/2 + h (kappa - z0)                          (E at a = 1/2, x = 1/2, R = 1)
#   small rows: h (17/50 - z0) <= ly/2 ;  Gram: ly >= 11 b/6 ;  supply: ell >= 7 h/37
#   geometry: ly = lx + b, h = 1 + ell - lx, all lengths >= 0
for kappa in [1, 5/6, 2/3, 1/2, 0]:
    for z0 in [1/6]:
        p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
        v = p.new_variable(real=True, nonnegative=True)
        s, lx, ly, ell, b, P, h = [v[k] for k in "s lx ly ell b P h".split()]
        p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
        p.add_constraint(s >= 1 - z0*h + b/12 + P); p.add_constraint(2*P >= 2*lx + b - 1)
        p.add_constraint(s >= (1 - ly - ell)/2 + h*(kappa - z0))
        p.add_constraint(h*(QQ(17)/50 - z0) <= ly/2); p.add_constraint(ly >= 11*b/6); p.add_constraint(37*ell >= 7*h)
        p.set_objective(s)
        val = p.solve(); sol = p.get_values(v)
        print(f"kappa={str(QQ(kappa)):4s} z0={QQ(z0)}: min sigma0 = {QQ(val)} = {float(val):.5f}   " +
              ", ".join(f"{k}={QQ(sol[k])}" for k in "lx ly ell b h".split()))
def solve(z0, kappa, small=True, gram=True, hcap=None):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, h = [v[k] for k in "s lx ly ell b P h".split()]
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(s >= 1 - z0*h + b/12 + P); p.add_constraint(2*P >= 2*lx + b - 1)
    p.add_constraint(s >= (1 - ly - ell)/2 + h*(kappa - z0))
    if small: p.add_constraint(h*(QQ(17)/50 - z0) <= ly/2)
    if gram: p.add_constraint(ly >= 11*b/6)
    p.add_constraint(37*ell >= 7*h)
    if hcap is not None: p.add_constraint(h <= hcap)
    p.set_objective(s)
    try:
        val = p.solve(); sol = p.get_values(v)
        return f"{QQ(val)} = {float(val):.4f} (h = {float(sol['h']):.3f})"
    except Exception as e:
        return "unbounded (no wall left in this model)"
for z0 in [QQ(1)/6, QQ(1)/4]:
    print(f"z0 = {z0}, kappa = 0 (perfect cross-row cancellation):")
    print("   all constraints            ", solve(z0, 0))
    print("   without small rows          ", solve(z0, 0, small=False))
    print("   without Gram                ", solve(z0, 0, gram=False))
    print("   without both, h <= 2         ", solve(z0, 0, small=False, gram=False, hcap=2))
    print("   without both, h <= 3         ", solve(z0, 0, small=False, gram=False, hcap=3))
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
