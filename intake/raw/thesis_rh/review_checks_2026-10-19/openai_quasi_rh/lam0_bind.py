import sys
src = open(sys.argv[1]).read().split("# 1. Reproduce")[0]; ns = {}; exec(compile(src, "pb", "exec"), ns)
geometry, ALPHA = ns["geometry"], ns["ALPHA"]
def cert(lx, b):
    ly, ell, h, s0 = geometry(lx, b); best = 1e9
    for i in range(161):
        d = 1/50 + (ALPHA - 1/50)*i/160
        for j in range(21):
            x = 0.5*j/20
            E = -1 + lx/2 - b/12 + x*d*ell + h*(1 - d) + d*(3 - 4*lx - 2*b)/2
            best = min(best, -E)
    return best
for ell in [0.19, 0.198, 0.205, 0.22, 0.25, 0.30]:
    out = []
    for m in range(1, 60):
        b = 0.3*m/60; lx = (1 - ell - b)/2
        if lx <= 0: continue
        ly, ell_, h, s0 = geometry(lx, b)
        fails = [n for n, v in [("ly-ell-11b/6", ly-ell_-11*b/6), ("lx-ell", lx-ell_),
                 ("small rows", ly/2-h*(17/50-1/6)), ("h<s0", s0-h), ("cert(R=1-d)", cert(lx, b))] if v <= 0]
        out.append((round(b,3), fails))
    good = [o for o in out if not o[1]]
    print(f"ell={ell:.3f} s0={11/12-ell/4:.4f}:", "feasible at b="+str(good[0][0]) if good else "fails: "+str(sorted({f for o in out for f in o[1]})))
