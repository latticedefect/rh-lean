import sys, time
sys.path.insert(0, '.')
import levels_core as K, mpmath as mp
for dps in (22, 34):
    K.mp.mp.dps = dps; K.eps = mp.mpf(10)**(-dps-8)
    t0 = time.time()
    vals = [K.R(j, mp.mpc(0.8, 15.7)) for j in (1, 8, 64)]
    print(dps, [mp.nstr(v, 12) for v in vals], "L =", mp.nstr(K.Lfun(mp.mpc(0.8, 15.7)), 12), "%.2fs" % (time.time()-t0), flush=True)
