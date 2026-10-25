src = open("rowcount_levers.py").read().split("# 1. reproduce")[0]
ns = {}; exec(src, ns)
R_count, geometry, D = ns["R_count"], ns["geometry"], ns["D"]
import numpy as np
X = np.linspace(0, 0.5, 11); target = -49 / 440640
ell, h, C0, cd = geometry(0.874)
def worst(xs, **kw):
    return max(C0 + cd*d + ell*x*d - h*(1 - R_count(d, x, **kw)) for d in D for x in xs)
def bisect(f, lo, hi):          # f(lo) > 0 >= f(hi)
    if f(hi) > 0: return None
    for _ in range(40):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if f(m) <= 0 else (m, hi)
    return hi
a_x0 = bisect(lambda a: worst([0.0], alpha=a) - target, 5/6, 0.5)
print(f"front 1 (x=0): slope alpha must drop 5/6 -> {a_x0:.4f}  ({a_x0 - 5/6:+.4f})")
a_all = bisect(lambda a: worst(X, alpha=a) - target, 5/6, 0.4)
print(f"alpha alone, all x: 5/6 -> {a_all:.4f}  ({a_all - 5/6:+.4f})" if a_all else "alpha alone: not enough down to 0.4")
cM = bisect(lambda m: worst(X, alpha=a_x0, cM=m) - target, 0.5, 0.99)
print(f"with alpha={a_x0:.4f}: inverse capacity c_M 1/2 -> {cM:.4f} (x{cM/0.5:.3f})" if cM else "c_M: not enough")
c = bisect(lambda v: worst(X, alpha=a_x0, c=v) - target, 2/9, 0.6)
print(f"with alpha={a_x0:.4f}: plain capacity c 2/9 -> {c:.4f} (x{c/(2/9):.3f})" if c else "c: not enough")
