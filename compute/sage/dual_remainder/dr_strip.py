# strip-zero part of R_level: (level strip zeros, Im <= 40.3) - (L(eta) zeros, Im <= 39.7), both truncated alike;
# independent of the dual side (uses only A0, Zstrip, Zeta from forms json).
import sys, json
import mpmath as mp
mp.mp.dps = 40
for fn in sys.argv[1:]:
    F = json.load(open(fn))
    for spn, sp in F['spans'].items():
        n = len(sp); Nm = mp.matrix(n, n); D = mp.matrix(n, n)
        for a, k in enumerate(sp):
            for b, l in enumerate(sp):
                e = F['mats']['%d,%d' % (min(k, l), max(k, l))]
                Nm[a, b] = mp.mpf(e['A0']); D[a, b] = mp.mpf(e['Zstrip']) - mp.mpf(e['Zeta'])
        Li = mp.inverse(mp.cholesky(Nm)); X = Li * D * Li.T; X = (X + X.T) / 2
        ev = sorted(mp.eigsy(X, eigvals_only=True))
        print("p=%d %-7s Zstrip - Zeta: n_neg %d  lam_min %s  lam_max %s" % (F['p'], spn, sum(1 for x in ev if x < -1e-25), mp.nstr(ev[0], 5), mp.nstr(ev[-1], 5)))
