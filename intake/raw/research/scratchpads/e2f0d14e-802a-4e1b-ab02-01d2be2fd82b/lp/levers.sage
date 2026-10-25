# Exact LP: the any-cancellation floor 583/832 and the four constraints behind it.
# Variables >= 0: s, lx, ly, ell, b, P, h.  Geometry: ly = lx + b, h = 1 + ell - lx.
#   low:        s >= 1 - z0 h + b/G + P          (z0 = 1/6, G = 12)
#   penalty:    P >= pen (lx + ly - 1)           (pen = 1/2)
#   small rows: h (zc - z0) <= ly/2              (zc = 17/50)
#   Gram:       ly >= g b                        (g = 11/6)
#   supply:     37 ell >= 7 h
# The high side is dropped (583/832 holds for every kappa without it).
def solve(z0=QQ(1)/6, G=12, pen=QQ(1)/2, zc=QQ(17)/50, g=QQ(11)/6, sup=QQ(7)/37,
          use_pen=True, use_small=True, use_gram=True, use_sup=True, hcap=None):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s, lx, ly, ell, b, P, h = [v[k] for k in "s lx ly ell b P h".split()]
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(s >= 1 - z0*h + b/G + P)
    if use_pen:   p.add_constraint(P >= pen*(lx + ly - 1))
    if use_small: p.add_constraint(h*(zc - z0) <= ly/2)
    if use_gram:  p.add_constraint(ly >= g*b)
    if use_sup:   p.add_constraint(ell >= sup*h)
    if hcap is not None: p.add_constraint(h <= hcap)
    p.set_objective(s)
    try:
        val = p.solve(); sol = p.get_values(v)
        return QQ(val), {k: QQ(sol[k]) for k in "lx ly ell b P h".split()}
    except Exception:
        return None, None

def show(label, r):
    val, sol = r
    if val is None:
        print(f"  {label:44s} unbounded below")
    else:
        print(f"  {label:44s} {str(val):>10s} = {float(val):.4f}   " + " ".join(f"{k}={sol[k]}" for k in ["lx","ly","ell","b","P","h"]))

print("Baseline and each constraint dropped:")
show("all four (+ supply)", solve())
show("drop penalty", solve(use_pen=False))
show("drop small rows", solve(use_small=False))
show("drop Gram", solve(use_gram=False))
show("drop supply", solve(use_sup=False))

def threshold(param, lo, hi, make, target=QQ(1)/2, steps=60):
    # smallest change of one constant reaching sigma0 <= target (monotone bisection, exact rationals)
    f = lambda x: solve(**make(x))[0]
    vlo, vhi = f(lo), f(hi)
    if vhi is None or vhi > target:
        return None, vhi
    a, b_ = QQ(lo), QQ(hi)
    for _ in range(steps):
        m = (a + b_)/2
        val = f(m)
        if val is not None and val <= target: b_ = m
        else: a = m
    return b_, f(b_)

print("\nEach constant moved alone (others at OpenAI's values):")
for zc in [QQ(17)/50, QQ(3)/10, QQ(1)/4, QQ(1)/5, QQ(1)/6]:
    show(f"small-row constant zc = {zc}", solve(zc=zc))
for g in [QQ(11)/6, QQ(3)/2, 1, QQ(1)/2, 0]:
    show(f"Gram constant g = {g}", solve(g=g))
for pen in [QQ(1)/2, QQ(1)/4, QQ(1)/8, 0]:
    show(f"penalty coefficient = {pen}", solve(pen=pen))
for G in [12, 24, 48, 10**6]:
    show(f"low-side Gram cost b/{G}", solve(G=G))
for z0 in [QQ(1)/6, QQ(1)/5, QQ(1)/4, QQ(1)/3]:
    show(f"theta gain z0 = {z0} (zc - z0 fixed at 13/75)", solve(z0=z0, zc=z0 + QQ(13)/75))
