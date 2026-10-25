"""
226b_boosted_pairing_gate.sage (2026-08-31)
Conventions gate (validator): the boosted phase-measure pairing vs the direct
zero side vs W. B(tau) = int_{-L}^{L} A_g(t) e^{|t|/2} cos(tau t) dt with the
cosh-carrier A_g closed form; pairing P = int B(2r) d(r) dr over the 226 grid
(raw receipt); compare 2*sum_{gamma<=120} ghat(gamma)^2 and W from 225.
"""
import json
import numpy as np
from math import sinh, cosh, pi as MPI, exp as mexp
A226 = np.loadtxt("_out/226_phase_density.txt")
rs, dd = A226[:, 0], A226[:, 1]
gam = np.array(json.load(open("_out/74_zeta_zeros.json"))["gammas"])[:400]
def Acorr(t, L):
    t = abs(t)
    if t >= L: return 0.0
    return sinh((L - t)/2.0) + ((L - t)/2.0)*cosh(t/2.0)
def ghat(tau, L):
    a = 0.5
    return 2.0*(a*sinh(a*L/2.0)*np.cos(tau*L/2.0) + tau*cosh(a*L/2.0)*np.sin(tau*L/2.0))/(a*a + tau*tau)
W225 = {4.0: 0.16758, 6.0: 0.53968}  # from _out/225 receipts (P - 2comb)
res = {}
ts = np.linspace(0.0, 8.0, 8001)
for L in [4.0, 6.0]:
    tloc = ts[ts <= L]
    Av = np.array([Acorr(t, L) for t in tloc])
    boost = Av*np.exp(tloc/2.0)
    def B(tau):
        # int_{-L}^{L} A e^{|t|/2} cos = 2 int_0^L
        return 2.0*np.trapezoid(boost*np.cos(tau*tloc), tloc)
    Bv = np.array([B(2.0*r) for r in rs])
    P_pair = float(np.trapezoid(Bv*dd, rs))
    zside = 2.0*float(sum(ghat(g, L)**2 for g in gam if g <= 120.0))
    # constant scan: the derivation predicts P_pair = c0 * zside; report the ratio
    print("L=%.0f  P_pair(boosted,d)=%.5f   2*Sum ghat^2=%.5f   ratio=%.5f   W(225)=%.5f  P/W=%.4f" %
          (L, P_pair, zside, P_pair/zside if zside else float('nan'), W225[L], P_pair/W225[L]), flush=True)
    res["L%.0f" % L] = {"P_pair": P_pair, "zero_side": zside,
                        "ratio": P_pair/zside, "W225": W225[L]}
json.dump(res, open("_out/226b_boosted_pairing_gate.json", "w"), indent=1)
print("226b DONE", flush=True)
