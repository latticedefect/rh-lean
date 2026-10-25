load("levers_core.sage")
for zc in [QQ(17)/50, QQ(14)/51, QQ(7)/40]:
    lo, hi = QQ(0), QQ(1)
    for _ in range(40):
        m = (lo+hi)/2
        if solve(zc=zc, kappa=m)[0] == QQ(1)/2: lo = m
        else: hi = m
    print(f"zc = {zc}: floor 1/2 iff kappa <= ~{float(lo):.6f}; floors at kappa 1, 5/6: {solve(zc=zc,kappa=1)[0]}, {solve(zc=zc,kappa=QQ(5)/6)[0]}")
