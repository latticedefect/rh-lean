load("levers_core.sage")
def val(**kw):
    v, s = solve(**kw); return v, s
def fmt(v): return "none" if v is None else f"{v} = {float(v):.4f}"
def thresh(make, lo, hi, kappa, steps=50):
    # largest relaxation 'hi' side reaches 1/2; bisect for the exact switch point
    if val(kappa=kappa, **make(hi))[0] != QQ(1)/2: return None
    if val(kappa=kappa, **make(lo))[0] == QQ(1)/2: return lo
    a, b = QQ(lo), QQ(hi)
    for _ in range(steps):
        m = (a + b)/2
        if val(kappa=kappa, **make(m))[0] == QQ(1)/2: b = m
        else: a = m
    return b
print("floors with the high side (sigma0 floored at 1/2):")
print(f"{'':34s}" + "".join(f"{'k='+str(k):>18s}" for k in ["1","5/6","1/2","0"]))
rows = [("OpenAI constants", {}), ("drop penalty", dict(use_pen=False)), ("drop small rows", dict(use_small=False)),
        ("drop Gram", dict(use_gram=False)), ("zc = 1/4", dict(zc=QQ(1)/4)), ("penalty 1/4", dict(pen=QQ(1)/4)),
        ("z0 = 1/4 (zc = z0+13/75)", dict(z0=QQ(1)/4, zc=QQ(1)/4+QQ(13)/75)),
        ("z0 = 1/3 (zc = z0+13/75)", dict(z0=QQ(1)/3, zc=QQ(1)/3+QQ(13)/75))]
for name, kw in rows:
    print(f"{name:34s}" + "".join(f"{float(val(kappa=k, **kw)[0]):>18.4f}" for k in [1, QQ(5)/6, QQ(1)/2, 0]))
print("\nexact switch points to reach 1/2 (kappa = 0, i.e. the high side never binds):")
t = thresh(lambda x: dict(zc=x), QQ(17)/50, QQ(1)/4, 0); print("  small-row constant zc <=", t, float(t))
t = thresh(lambda x: dict(pen=x), QQ(1)/2, QQ(1)/4, 0); print("  penalty coefficient  <=", t, float(t))
t = thresh(lambda x: dict(z0=x, zc=x+QQ(13)/75), QQ(1)/6, QQ(1)/3, 0); print("  theta gain z0        >=", t, float(t))
print("\nsame switch points with square-root cancellation kappa = 1/2:")
for name, mk, lo, hi in [("zc", lambda x: dict(zc=x), QQ(17)/50, QQ(1)/6), ("penalty", lambda x: dict(pen=x), QQ(1)/2, 0),
                         ("z0", lambda x: dict(z0=x, zc=x+QQ(13)/75), QQ(1)/6, QQ(1)/2)]:
    t = thresh(mk, lo, hi, QQ(1)/2); print(f"  {name}: {t}" + ("" if t is None else f" = {float(t):.4f}"))
print("\nbest floor for each kappa when zc, penalty, z0 are pushed to their limits (zc = z0, pen = 0):")
for k in [1, QQ(5)/6, QQ(2)/3, QQ(1)/2, QQ(1)/3, 0]:
    print(f"  kappa = {k}: {fmt(val(kappa=k, zc=QQ(1)/6, pen=0)[0])}")
