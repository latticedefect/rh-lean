import sys
src = open(sys.argv[1]).read().split("# 1. Reproduce")[0]; ns = {}; exec(compile(src, "pb", "exec"), ns)
geometry, min_certificate = ns["geometry"], ns["min_certificate"]
for ell in [1/6 + 1e-3, 0.17, 0.18, 0.20]:
    rows = []
    for k in range(1, 200):
        b = 0.3 * k / 200
        lx = (1 - ell - b) / 2
        ly, ell_, h, s0 = geometry(lx, b)
        c = {"ly-ell-11b/6>=0": ly - ell_ - 11*b/6, "lx-ell>=0": lx - ell_,
             "small rows": ly/2 - h*(17/50 - 1/6), "h<sigma0": s0 - h}
        if all(v >= 0 for v in c.values()):
            rows.append((round(b, 4), round(min_certificate(lx, b, 200, 30), 6)))
    if rows:
        best = max(rows, key=lambda r: r[1])
        print(f"ell={ell:.4f} sigma0={11/12-ell/4:.5f}: low-side OK for b in [{rows[0][0]},{rows[-1][0]}]; best certificate min {best[1]} at b={best[0]}")
    else:
        print(f"ell={ell:.4f}: no b passes the low-side/small-row/central constraints")
