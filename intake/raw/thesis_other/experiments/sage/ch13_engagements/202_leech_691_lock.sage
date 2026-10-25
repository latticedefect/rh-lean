#!/usr/bin/env sage
# 202: THE 691-LOCK, GLOBAL SETUP. Exact identity (from Theta_Leech =
# E12 - (65520/691)Delta):  r_Lambda(2n) = (65520/691)(sigma_11(n) - tau(n)),
# hence  zeta(s)zeta(s-11) = L(s,Delta) + (691/65520) Z(s),
# Z(s) = sum r(2n) n^{-s}.  At a zeta zero rho: L(rho,Delta) = -(691/65520) Z(rho).
# TEST: compute L(s,Delta) from tau(n) and Z(s) from the Leech counts r(2n)
# INDEPENDENTLY (incomplete-gamma continuations), and check the lock at rho_1.
# Self-validation first at s=14 (absolutely convergent region).
from mpmath import mp, mpf, mpc, gammainc, zeta as mpzeta, pi as mppi
mp.dps = 30
NC = 120  # coefficients
d = delta_qexp(NC+1)
tau = [Integer(d[n]) for n in range(NC+1)]
sig = [0]+[sigma(n,11) for n in range(1,NC+1)]
r = [Integer(0)]+[Integer(65520)*(sig[n]-tau[n])/Integer(691) for n in range(1,NC+1)]
assert all(x in ZZ and x>=0 for x in r[1:]), "Leech counts integer/nonneg"
print("r(2),r(4),r(6) =", r[1], r[2], r[3], " (196560 check:", r[1]==196560, ")")
twopi = 2*mppi
def Lam_cusp(s, a):
    # completed weight-12 level-1 cusp L: Lam(s)=(2pi)^{-s}Gamma(s)L(s)
    # = sum a_n [ G(s,2pi n) + G(12-s, 2pi n) ],  G(s,x)=x^{-s}*Gamma(s,x)
    s = mpc(s); tot = mpc(0)
    for n in range(1, NC+1):
        x = twopi*n
        tot += a[n]*( x**(-s)*gammainc(s, x) + x**(s-12)*gammainc(12-s, x) )
    return tot
def Lam_theta(s):
    # completed Z: Lam_Z(s) = int_0^inf (Theta(it)-1) t^{s-1} dt with
    # Theta(it)-1 = sum r(2n) e^{-2pi n t};  split at t=1, use FE of Theta
    # (weight 12, level 1): Theta(i/t) = t^12 Theta(it):
    # Lam_Z(s) = sum r(2n)[G'(s,n) + G'(12-s,n)] - 1/s - 1/(12-s),
    # G'(s,n) = (2pi n)^{-s} Gamma(s, 2pi n)
    s = mpc(s); tot = mpc(0)
    for n in range(1, NC+1):
        x = twopi*n
        tot += r[n]*( x**(-s)*gammainc(s, x) + x**(s-12)*gammainc(12-s, x) )
    return tot - 1/s - 1/(12-s)
def Z_dirichlet(s):
    # Z(s) = Lam_Z(s) / [(2pi)^{-s} Gamma(s)] * (2pi)^{-s}... careful:
    # Lam_Z(s) = (2pi)^{-s}Gamma(s) * sum r(2n) n^{-s}  (by the Mellin)
    from mpmath import gamma
    s = mpc(s)
    return Lam_theta(s) / ( (twopi)**(-s) * gamma(s) )
def L_delta(s):
    from mpmath import gamma
    s = mpc(s)
    return Lam_cusp(s, tau) / ( (twopi)**(-s) * gamma(s) )
# ---- validation at s=14 (everything converges directly) ----
s0 = mpf(14)
Zdir_direct = sum(mpf(r[n])/mpf(n)**14 for n in range(1, NC+1))
Ldelta_direct = sum(mpf(tau[n])/mpf(n)**14 for n in range(1, NC+1))
print("validate Z(14):  cont =", mp.nstr(Z_dirichlet(s0).real, 12), "  direct =", mp.nstr(Zdir_direct,12))
print("validate L(14):  cont =", mp.nstr(L_delta(s0).real, 12),    "  direct =", mp.nstr(Ldelta_direct,12))
lockL = L_delta(s0) + mpf(691)/mpf(65520)*Z_dirichlet(s0)
zz = mpzeta(s0)*mpzeta(s0-11)
print("validate LOCK at s=14:  L + cZ =", mp.nstr(lockL.real,12), "  zeta*zeta(s-11) =", mp.nstr(zz.real,12))
# ---- THE TEST: the lock at the first zeta zeros ----
print()
print("THE LOCK AT ZETA ZEROS  (independent L(Delta) and Z must cancel):")
print("  rho            |L + (691/65520) Z|      |zeta(s)zeta(s-11)|    cancel-ratio")
from mpmath import zetazero
for k in [1,2,3]:
    rho = zetazero(k)
    L = L_delta(rho); Z = Z_dirichlet(rho)
    lock = L + mpf(691)/mpf(65520)*Z
    ref = mpzeta(rho)*mpzeta(rho-11)
    scaleL = abs(L)
    print(f"  rho_{k} = 1/2+{mp.nstr(rho.imag,8)}i   |lock| = {mp.nstr(abs(lock),4)}   |zz| = {mp.nstr(abs(ref),4)}   |lock|/|L| = {mp.nstr(abs(lock)/scaleL,4)}")
# off-line control: same t, Re = 0.7 (no zero there -> no cancellation)
s_off = mpc(mpf("0.7"), zetazero(1).imag)
L = L_delta(s_off); Z = Z_dirichlet(s_off)
lock = L + mpf(691)/mpf(65520)*Z
ref = mpzeta(s_off)*mpzeta(s_off-11)
print(f"  CONTROL Re=0.7,t=γ₁: |lock| = {mp.nstr(abs(lock),4)}   |zz| = {mp.nstr(abs(ref),4)}   |lock|/|L| = {mp.nstr(abs(lock)/abs(L),4)}")
