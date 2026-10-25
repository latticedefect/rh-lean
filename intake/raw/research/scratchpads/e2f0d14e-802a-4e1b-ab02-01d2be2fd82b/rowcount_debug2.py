src = open("rowcount_levers.py").read().split("# 1. reproduce")[0]
ns = {}; exec(src, ns)
R_count, geometry, D, X, worst_E = ns["R_count"], ns["geometry"], ns["D"], ns["X"], ns["worst_E"]
ell, h, C0, cd = geometry(0.874)
for kw in [dict(), dict(alpha=0.68), dict(alpha=0.70), dict(c=0.40), dict(cM=0.95), dict(cM=0.70)]:
    rows = sorted(((C0 + cd*d + ell*x*d - h*(1 - R_count(d, x, **kw)), d, x) for d in D for x in X), reverse=True)[:1]
    E, d, x = rows[0]
    print(f"{str(kw):18s} worst E={E:+.5f} at delta={d:.3f} x={x:.2f}")
