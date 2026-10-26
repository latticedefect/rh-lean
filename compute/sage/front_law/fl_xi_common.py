# Xi_p (symmetric photon level, trivial CM(-108) row with the photon constant, eps = -1; photon_renorm.sage /
# photon_xi_count.sage recipe re-typed): with Nr = p/108, Y = sqrt108/2pi, X = sqrt p/2pi,
#   Lambda_lev(s) = sum_n S(n)[(X/n)^s Gamma(s, n/X) + (X/n)^{2-s} Gamma(2-s, n/X)] + S0/(s-2) - S0/s   (A = 1, eps = -1)
#   R(s) = F(s) - X^{2-2s} Gamma(2-s) L_*(2-s)/Gamma(s)   (the res terms cancel at eps = -1), F = Lambda_lev/(6 X^s Gamma(s))
#   Lambda_R(s) = Y^s Gamma(s) R(s) = Nr^{-s/2} Lambda_lev(s)/6 - Nr^{1-s} Lambda_*(s-1),  Lambda_*(s) = Y^s Gamma(s) L_*(s)
#   Xi_p(1/2+it) = Re Lambda_R(1/2+it);  e(t) = Xi_p(1/2+it) - Lambda_*(1/2+it)   (real)
# L_*(s) = zeta(s) L(s, chi_-3) (1 + 2 4^-s)(1 - 3^-s + 3 9^-s)  (PHOTON_RESULTS.md; = L(eta_0) E).
import math, mpmath as mp, numpy as np
def chi3(n):
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)
def Lstar(s):
    s = mp.mpc(s)
    return mp.zeta(s) * mp.dirichlet(s, [0, 1, -1]) * (1 + 2 * mp.power(4, -s)) * (1 - mp.power(3, -s) + 3 * mp.power(9, -s))
def Lam_star(s):
    s = mp.mpc(s); Y = mp.sqrt(108) / (2 * mp.pi)
    return Y ** s * mp.gamma(s) * Lstar(s)
def Lam_lev(S, p, s):
    s = mp.mpc(s); X = mp.sqrt(p) / (2 * mp.pi); tot = mp.mpc(0)
    tol = mp.mpf(10) ** (-mp.mp.dps + 3) * mp.exp(-mp.pi * abs(s.imag) / 2)
    for n in range(1, len(S)):
        if S[n] == 0: continue
        u = n / X
        w = (X / n) ** s * mp.gammainc(s, u) + (X / n) ** (2 - s) * mp.gammainc(2 - s, u)
        tot += int(S[n]) * w
        if u > 3 * abs(s) + 10 and abs(w) * abs(S[n]) * 1e3 < tol: break
    else:
        raise RuntimeError("Lam_lev: S too short")
    S0 = int(S[0])
    return tot + S0 / (s - 2) - S0 / s
def e_and_star(S, p, t, dps=None):
    if dps is None: dps = int(22 + t * math.pi / 2 / math.log(10))
    with mp.workdps(dps):
        s = mp.mpc(0.5, t); Nr = mp.mpf(p) / 108
        LR = Nr ** (-s / 2) * Lam_lev(S, p, s) / 6 - Nr ** (1 - s) * Lam_star(s - 1)
        Ls = Lam_star(s)
        ER = (LR - Ls) * 6 * Nr ** (s / 2)          # = Lambda_lev(s) - Phi_*(s) - Phi_*(2-s), Phi_* = 6 X^s Gamma(s) L_*
        return float(mp.re(LR) - mp.re(Ls)), float(mp.re(Ls)), float(mp.im(LR)), float(abs(Ls / (mp.power(mp.sqrt(108) / (2 * mp.pi), s) * mp.gamma(s)))), complex(ER)
