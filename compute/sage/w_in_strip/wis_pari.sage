# wis_pari.sage -- cross-check of the mpmath Lambda_eta (wis_common.lam_eta_mp, from a(n)) against PARI: L(eta,s) = zeta_{Q(2^(1/3))}(s)/zeta(s).
import sys, numpy as np, mpmath as mp
sys.path.insert(0, '.'); sys.dont_write_bytecode = True
import fl_common as F, wis_common as W
d = F.load(5003)
pari.allocatemem(2*10^9, silent=True)
Lk = pari('lfuncreate(x^3-2)')
for s in [complex(0.534, 7.2013), complex(0.5, 14.0), complex(1, 2)]:
    lp = complex(pari.lfun(Lk, pari(CC(s))) / pari.zeta(pari(CC(s))))
    with mp.workdps(40):
        lm = complex(W.lam_eta_mp(d["aeta"], mp.mpc(s.real, s.imag)) / ((mp.sqrt(108) / (2 * mp.pi)) ** mp.mpc(s) * mp.gamma(mp.mpc(s))))
    print("s = %s: L(eta) PARI %s, mpmath from a(n) %s, rel diff %.1e" % (s, lp, lm, abs(lp - lm) / abs(lp)))
