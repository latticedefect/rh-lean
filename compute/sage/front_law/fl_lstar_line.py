# fl_lstar_line.py -- Lambda_*(1/2+it) (real) on t in [0.25, 26.05] step 0.0005 and its zeros (level independent). -> lstar_line.npz
import sys, time; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
from multiprocessing import Pool
import fl_xi_common as XI
TT = np.round(np.arange(0.25, 26.05, 0.0005), 5)
def f(t):
    with mp.workdps(20 + int(t * 0.7)):
        return float(mp.re(XI.Lam_star(mp.mpc(0.5, t))))
if __name__ == "__main__":
    t0 = time.time()
    with Pool(3) as P: v = np.array(P.map(f, TT, chunksize=200))
    z = []
    for i in np.nonzero(np.sign(v[:-1]) * np.sign(v[1:]) < 0)[0]:
        z.append(float(mp.findroot(lambda x: mp.re(XI.Lam_star(mp.mpc(0.5, x))), (TT[i], TT[i + 1]), solver="anderson")))
    np.savez("lstar_line.npz", t=TT, v=v, zeros=np.array(z))
    print("zeros of Lambda_* on the line, t <= 26:", len(z), np.round(z, 4).tolist(), "%.0fs" % (time.time() - t0))
