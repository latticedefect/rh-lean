# hb_region, step 2: L(eta, s) on the analysis grid, for the front mask |F_p - L(eta)| < eps.
# Usage: sage hb_leta.sage NCPU        -> leta_grid.npz, leta.log
# L(eta, s) = zeta_{Q(2^(1/3))}(s)/zeta(s): PARI lfundiv(lfuncreate(x^3-2), lfuncreate(1)) (conductor 108, gammaV [0,1]),
# as ../forward_zeros/fz_front.sage. Grid: sigma = 0.50 + 0.01 a (a = 0..70), t = 0.05 k (k = 1..800).
import sys, os, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
NCPU = int(sys.argv[1]) if len(sys.argv) > 1 else 12
T0 = time.time()
SIG = np.round(0.5 + 0.01 * np.arange(71), 10); TT = 0.05 * np.arange(1, 801)

@parallel(ncpus=NCPU)
def row(a):
    pari.set_real_precision(30)
    L = pari('lfundiv(lfuncreate(x^3-2),lfuncreate(1))'); Li = pari.lfuninit(L, [1, 2.1, 41])
    s0 = float(SIG[a])
    return [complex(pari.lfun(Li, CC(s0, float(t)))) for t in TT]

V = np.zeros((len(SIG), len(TT)), complex)
for (args, kw), v in row(list(range(len(SIG)))):
    V[args[0]] = v
pari.set_real_precision(30)
L = pari('lfundiv(lfuncreate(x^3-2),lfuncreate(1))')
gam = [float(g) for g in pari.lfunzeros(L, 41)]
np.savez_compressed("leta_grid.npz", SIG=SIG, TT=TT, L=V, gamma=np.array(gam))
print("[%6.1fs] L(eta) on %d x %d grid; |L| range %.3g..%.3g; %d zeros 1/2+i gamma with gamma <= 41, first %s" % (
    time.time() - T0, len(SIG), len(TT), np.abs(V).min(), np.abs(V).max(), len(gam), gam[:3]))
