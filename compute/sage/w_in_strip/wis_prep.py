# wis_prep.py -- write the integer coefficient inputs inp_eta_<p>.npz for wis_nodes.sage (eta row; rows read in place, not copied
# into rh-lean or new-physics; this scratch npz holds S, D, a only).  Usage: sage -python wis_prep.py 5003 20021
import sys, math; sys.dont_write_bytecode = True
import numpy as np, fl_common as F
for p in map(int, sys.argv[1:]):
    d = F.load(p)
    S = np.round(d["S"]).astype(np.int64); D = np.round(d["D"]).astype(np.int64); a = np.round(d["aeta"]).astype(np.int64)
    assert np.all(S == d["S"]) and np.all(D == d["D"]) and np.all(a == d["aeta"])
    N = p // 108
    assert np.all(D[1:N + 1] == 0) and np.all(S[1:N + 1] == 6 * a[1:N + 1])
    np.savez("inp_eta_%d.npz" % p, S=S, D=D, a=a, p=p, N=N, n0=d["n0"], tw=6.0, kind="eta")
    print(p, "N", N, "n0", d["n0"], "NMAX", len(S) - 1, "S(n0), D(n0)", S[d["n0"]], D[d["n0"]])
