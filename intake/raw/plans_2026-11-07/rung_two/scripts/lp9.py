import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lp8.py")).read().split("rates = list")[0])
rates = list(np.geomspace(0.5, 60, 30)); pm = list(np.linspace(0, 8, 81))
for dip in [False, True]:
    for meth in ["highs-ds"]:
        run2(rates, 3, pm, 600, dip, "%s, 30x4 rates + 81 pm, T=600, %s" % ("photon+dipole" if dip else "photon only", meth), method=meth)
