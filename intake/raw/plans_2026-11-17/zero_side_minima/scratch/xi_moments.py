# xi_moments.py -- quick test: the two-level reading of photon_lock's lock from Riemann's Xi alone.
# If u0 -> Phi/||Phi|| and u1 -> Gram-Schmidt of Phi'' against Phi (transforms Xi and t^2 Xi), then with
# m_k = int t^{2k} Xi(t)^2 dt / int Xi(t)^2 dt:  c1/c0 -> (1/4 + m1)/sqrt(m2 - m1^2),  q -> 1/(1 + (c1/c0)^2).
# Next order (u2 from Phi''''): the 3x3 Hankel version, printed too.
import mpmath as mp
mp.mp.dps = 30
Xi = lambda t: mp.re(mp.xi(mp.mpf(1)/2 + 1j * t)) if hasattr(mp, 'xi') else None
def Xi(t):
    s = mp.mpf(1) / 2 + 1j * mp.mpf(t)
    return mp.re(s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))
pts = [0, 5, 10, 14, 20, 30, 40, 60, 80, 110, 150]
M = [2 * mp.quad(lambda t: t ** (2 * k) * Xi(t) ** 2, pts) for k in range(5)]
m = [M[k] / M[0] for k in range(5)]
print('moments of Xi^2: m1 = <t^2> =', mp.nstr(m[1], 12), ' m2 = <t^4> =', mp.nstr(m[2], 12), ' m3', mp.nstr(m[3], 8), ' m4', mp.nstr(m[4], 8))
print('check Xi(i/2) = xi(0) = 1/2:', mp.re((lambda s: s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))(mp.mpf(0) + mp.mpf('1e-30'))))
r = (mp.mpf(1) / 4 + m[1]) / mp.sqrt(m[2] - m[1] ** 2)
print('two-level reading: |c1/c0| ->', mp.nstr(r, 10), '   q -> c0^2/(c0^2+c1^2) =', mp.nstr(1 / (1 + r ** 2), 10), '   16/25 =', 0.64, ' 3/4')
# Gram-Schmidt in the basis 1, t^2, t^4 (monomials times Xi) under Xi^2 dt: orthonormal polys p0, p1, p2; c_k = p_k(i/2) * (1/2)/sqrt(M0)
# evaluation at t = i/2: t^2 = -1/4
H = mp.matrix([[m[i + j] for j in range(3)] for i in range(3)])
L = mp.cholesky(H); Li = mp.inverse(L)        # rows of Li: coefficients of orthonormal polys in (1, t^2, t^4)
ev = mp.matrix([1, -mp.mpf(1) / 4, mp.mpf(1) / 16])
c = Li * ev
print('orthonormal polys p_k(t^2) at t = i/2 (proportional to the pole moments c_k):', [mp.nstr(c[i], 10) for i in range(3)])
print('|c1/c0| =', mp.nstr(abs(c[1] / c[0]), 10), ' |c2/c0| =', mp.nstr(abs(c[2] / c[0]), 10))
