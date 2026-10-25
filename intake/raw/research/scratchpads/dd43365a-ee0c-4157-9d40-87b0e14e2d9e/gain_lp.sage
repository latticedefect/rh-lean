def floor(n, kap, rowlen=True, zc=QQ(17)/50):
    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    v = p.new_variable(real=True, nonnegative=True)
    s0, lx, ly, ell, b, P, h = [v[k] for k in ['s0','lx','ly','ell','b','P','h']]
    z0 = QQ(1)/n
    p.add_constraint(ly == lx + b); p.add_constraint(h == 1 + ell - lx)
    p.add_constraint(1 - z0*h + b/(2*n) + P <= s0)            # low: gain 1/n, exceptional Gram P^{1/n} -> b/(2n)
    p.add_constraint((lx + ly - 1)/2 <= P)                      # M - 1 penalty
    p.add_constraint((1 - ly - ell)/2 + h*(QQ(kap) - z0) <= s0) # high (floor bin)
    p.add_constraint(h*(zc - z0) <= ly/2)                       # small rows
    p.add_constraint(11*b/6 <= ly)                              # Gram length
    p.add_constraint(7*h <= 37*ell)                             # prime supply
    if rowlen: p.add_constraint(lx + ly + ell <= 1)             # row length (X Y slots <= Z)
    p.set_objective(s0)
    try:
        val = p.solve(); vals = p.get_values(v)
        return val, {k: vals[k] for k in ['lx','ly','ell','b','P','h']}
    except Exception as e:
        return 'unbounded/infeasible', str(e)[:60]
for n in [6, 2, 1]:
    for kap in [1, QQ(1)/2]:
        for rl in [False, True]:
            r = floor(n, kap, rl)
            print("n", n, "z0", 1/QQ(n), "kappa", kap, "rowlen", rl, "->", r[0], (float(r[0]) if r[0] not in ['unbounded/infeasible'] else ''), r[1])
