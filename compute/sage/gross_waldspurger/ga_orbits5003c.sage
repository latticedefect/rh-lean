import numpy as np
lev = np.load("../exp_hecke_generator/level_5003.npz")
B2 = matrix(ZZ, [[int(round(v)) for v in row] for row in lev["B2"]])
for g, e in B2.charpoly().factor():
    d = g.degree()
    if d < 100: continue
    # Newton power sums p1, p2, p3 from the coefficients
    c = [g[d - k] for k in range(4)]
    p1 = -c[1]; p2 = c[1] ** 2 - 2 * c[2]; p3 = -c[1] ** 3 + 3 * c[1] * c[2] - 3 * c[3]
    print("factor degree", d, "power sums p1 p2 p3 =", p1, p2, p3)
