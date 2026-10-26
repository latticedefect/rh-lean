# fl_xi_grid.py p NPROC -- e(t) = Xi_p(1/2+it) - Lambda_*(1/2+it) on t = 0.30 .. 26.00 step 0.05 (mpmath), -> xi_grid_<p>.json
import sys, json, time, math
sys.dont_write_bytecode = True
import numpy as np
from multiprocessing import Pool
import fl_common as F, fl_xi_common as XI
p = int(sys.argv[1]); NP = int(sys.argv[2])
d = F.load(p); S = np.round(d["G0"]).astype(np.int64)
assert S[0] == 9
TT = np.round(np.arange(0.30, 26.0001, 0.05), 4)
def work(t): return XI.e_and_star(S, p, float(t))
if __name__ == "__main__":
    t0 = time.time()
    with Pool(NP) as pool: res = pool.map(work, TT, chunksize=4)
    out = dict(p=p, t=TT.tolist(), e=[r[0] for r in res], lam_star=[r[1] for r in res], imLR=[r[2] for r in res],
               absLstar=[r[3] for r in res], ER=[[r[4].real, r[4].imag] for r in res], seconds=time.time() - t0)
    json.dump(out, open("xi_grid_%d.json" % p, "w"))
    print("p=%d done %.0fs" % (p, time.time() - t0))
