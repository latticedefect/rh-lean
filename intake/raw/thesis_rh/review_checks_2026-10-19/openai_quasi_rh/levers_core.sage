# Exact LP: the any-cancellation floor 583/832 and the four constraints behind it.
# Variables >= 0: s, lx, ly, ell, b, P, h.  Geometry: ly = lx + b, h = 1 + ell - lx.
#   low:        s >= 1 - z0 h + b/G + P          (z0 = 1/6, G = 12)
#   penalty:    P >= pen (lx + ly - 1)           (pen = 1/2)
#   small rows: h (zc - z0) <= ly/2              (zc = 17/50)
#   Gram:       ly >= g b                        (g = 11/6)
#   supply:     37 ell >= 7 h
# The high side is dropped (583/832 holds for every kappa without it).
def solve(z0=QQ(1)/6, G=12, pen=QQ(1)/2, zc=QQ(17)/50, g=QQ(11)/6, sup=QQ(7)/37,
          use_pen=True, use_small=True, use_gram=True, use_sup=True, hcap=None, kappa=None):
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
    if kappa is not None: p.add_constraint(s >= (1 - ly - ell)/2 + h*(kappa - z0))
    p.add_constraint(s >= QQ(1)/2)
    p.set_objective(s)
    try:
        val = p.solve(); sol = p.get_values(v)
        return QQ(val), {k: QQ(sol[k]) for k in "lx ly ell b P h".split()}
    except Exception:
        return None, None

