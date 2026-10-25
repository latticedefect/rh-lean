import importlib.util, sys
spec = importlib.util.spec_from_file_location("rl", "rowcount_levers.py")
src = open("rowcount_levers.py").read().split("# 1. reproduce")[0]
ns = {}; exec(src, ns)
R_count, geometry, D, X = ns["R_count"], ns["geometry"], ns["D"], ns["X"]
ell, h, C0, cd = geometry(0.874)
rows = sorted(((C0 + cd*d + ell*x*d - h*(1 - R_count(d, x)), d, x) for d in D for x in X), reverse=True)[:6]
for E, d, x in rows:
    print(f"E={E:+.5f} at delta={d:.3f} (a={(1+d)/2:.3f}) x={x:.2f}  R={R_count(d,x):.4f}  DH={1-d:.4f}  R(alpha=.75)={R_count(d,x,alpha=.75):.4f}")
