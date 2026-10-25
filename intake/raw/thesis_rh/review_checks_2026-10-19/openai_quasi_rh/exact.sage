load("levers_core.sage")
def v(**kw): return solve(**kw)[0]
eps = QQ(1)/10^9
for name, key, c, sgn, extra in [("zc", "zc", QQ(14)/51, 1, {}), ("pen", "pen", QQ(249)/832, 1, {}),
                                 ("z0", "z0", QQ(221)/825, -1, None)]:
    if extra is None:
        a = v(z0=c, zc=c+QQ(13)/75, kappa=0); b = v(z0=c - eps, zc=c - eps + QQ(13)/75, kappa=0)
    else:
        a = v(kappa=0, **{key: c}); b = v(kappa=0, **{key: c + sgn*eps})
    print(name, c, float(c), "at:", a, " just past:", float(b))
# kappa needed with the contour at the switch point and at 1/4
for zc in [QQ(14)/51, QQ(1)/4 + QQ(1)/1000]:
    for k in [QQ(1)/2, QQ(7)/12, QQ(2)/3, QQ(3)/4, QQ(5)/6]:
        print(f"zc={zc} kappa={k}: {float(v(zc=zc, kappa=k)):.4f}")
