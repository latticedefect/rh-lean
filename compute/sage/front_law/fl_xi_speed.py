import sys, time; sys.dont_write_bytecode=True
import fl_common as F, fl_xi_common as XI, numpy as np, mpmath as mp
for p in (5003, 100019):
    d=F.load(p); S=np.round(d["G0"]).astype(np.int64)
    t0=time.time(); r=XI.e_and_star(S,p,11.29); print(p,"t=11.29",r,"%.1fs"%(time.time()-t0))
    t0=time.time(); r=XI.e_and_star(S,p,0.5); print(p,"t=0.5",r,"%.1fs"%(time.time()-t0))
# check Lstar product vs PHOTON_RESULTS AFE value L_*(2) = 1.33874
print("L*(2)", XI.Lstar(2))
