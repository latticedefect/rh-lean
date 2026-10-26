# ss_leta.sage -- L(eta, s) = zeta_{Q(2^(1/3))}(s)/zeta(s) (PARI lfundiv, conductor 108) on the line Re s = 1,
# t in [0, 40.6] step 0.001, and its zeros 1/2 + i gamma, gamma <= 41.  -> leta.npz, leta.log
import time, numpy as np
t0 = time.time()
pari.set_real_precision(38)
L = pari('lfundiv(lfuncreate(x^3-2), lfuncreate(1))')
print("conductor", pari.lfunparams(L), "FE check", pari.lfuncheckfeq(L))
gam = [float(g) for g in pari.lfunzeros(L, 41)]
print("zeros gamma <= 41:", len(gam), gam[:4])
Li = pari.lfuninit(L, [1, 0.6, 41])
tt = np.arange(0, 40601) * 0.001
vals = np.array([complex(pari.lfun(Li, pari('1+%r*I' % float(t)))) for t in tt])
vh = np.array([complex(pari.lfun(Li, pari('0.5+%r*I' % float(t)))) for t in tt[::100]])
np.savez("leta.npz", t=tt, L1=vals, gam=np.array(gam), thalf=tt[::100], Lhalf=vh)
print("check |L(eta,1/2+i gamma_1)| =", abs(complex(pari.lfun(Li, pari('0.5+%r*I' % gam[0])))))
print("done %.1fs" % (time.time() - t0))
