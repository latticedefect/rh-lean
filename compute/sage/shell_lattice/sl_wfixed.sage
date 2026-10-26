# W = B(p) on the three CM cells: which cell is fixed (compare with the cell carrying the (1,1) shell)
import json
import sys
for p in [int(x) for x in sys.argv[1:]]:
    cells = json.load(open("sl_%d.json" % p))["cells"]
    W = BrandtModule(p).hecke_matrix(p)
    perm = [[j for j in range(W.ncols()) if W[c, j] != 0] for c in cells]
    print(p, "cells", cells, "W images", perm, "fixed index:", [i for i, c in enumerate(cells) if perm[i] == [c]])
