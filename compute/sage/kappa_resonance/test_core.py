import time, mpmath as mp, sys
sys.path.insert(0, '.')
import core
mp.mp.dps = 30
for nm in ('T', '0'):
    t0 = time.time(); sp = core.Span(nm); print(nm, 'span build %.2fs' % (time.time() - t0), len(sp.nzr))
    # check At against quadrature
    L = mp.mpf(3.3); s = mp.mpf('0.37')
    alist, C = sp.alist, sp.C
    def g(k, u): return mp.fsum(C[k][r] * mp.cospi(alist[r] * u / L) for r in range(sp.R)) if abs(u) <= L / 2 else 0
    A = sp.At(s)
    for (k, l) in [(0, 0), (3, 5), (15, 14), (7, 7)]:
        t = s * L
        q = mp.quad(lambda u: g(k, u) * g(l, u + t), mp.linspace(-L / 2, L / 2 - t, 9))
        print('  A[%d,%d]: closed %s quad %s diff %.2e' % (k, l, mp.nstr(L * A[k][l], 15), mp.nstr(q, 15), float(abs(L * A[k][l] - q))))
    M0 = sp.M0(L)
    for k in (0, 4, 15):
        q = mp.quad(lambda u: g(k, u) * mp.cosh(u / 2), mp.linspace(-L / 2, L / 2, 9))
        print('  M0[%d] closed %s quad %s' % (k, mp.nstr(M0[k], 15), mp.nstr(q, 15)))
    for tau in (mp.mpf(5.5), mp.mpc(14.1, -0.3)):
        gh = sp.ghat(L, tau)
        for k in (0, 9):
            q = mp.quad(lambda u: g(k, u) * mp.cos(tau * u), mp.linspace(-L / 2, L / 2, 9))
            print('  ghat[%d](%s) closed %s quad %s' % (k, tau, mp.nstr(gh[k], 12), mp.nstr(q, 12)))
