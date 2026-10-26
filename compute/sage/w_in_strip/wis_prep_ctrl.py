# wis_prep_ctrl.py -- control inputs: the random photon-free vectors of sector_split (ss_control.sage, seeds 0..2, raw and bal) at
# 5003. No CM window, so no target: tw = 0, the "edge" is theta_S itself and E = Lambda_S, E+- = its two W-sectors.
import sys, numpy as np; sys.dont_write_bytecode = True
p = 5003; Z = np.load("ctrl_%d.npz" % p)
for sd in range(3):
    for kind in ("raw", "bal"):
        S = Z["s%d_%s_S" % (sd, kind)].astype(float); D = Z["s%d_%s_D" % (sd, kind)].astype(float)
        S[0] = 0; D[0] = 0
        np.savez("inp_ctrl%d%s_%d.npz" % (sd, kind, p), S=S, D=D, a=np.zeros_like(S), p=p, N=0, n0=1, tw=0.0, kind="ctrl")
        print(sd, kind, "S(1..4)", np.round(S[1:5], 4), "D(1..4)", np.round(D[1:5], 4), "NMAX", len(S) - 1)
