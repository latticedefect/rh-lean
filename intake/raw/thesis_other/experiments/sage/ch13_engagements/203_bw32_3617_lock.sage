#!/usr/bin/env sage
# 203: THE 3617-LOCK AT 32D — the 691-lock one octave up, in the vapor.
# Theta_BW32 = E16 - (16320/3617) f16  (f16 = E4*Delta, the unique wt-16 cusp form)
# => r_BW(2n) = (16320/3617)(sigma_15(n) - a_n(f16)),  r_BW(2)=0 (ROOTLESS SKIP)
# => zeta(s)zeta(s-15) = L(s,f16) + (3617/16320) Z_BW(s)
# At zeta zeros rho: L(rho,f16) = -(3617/16320) Z_BW(rho). Verify independently.
from mpmath import mp, mpf, mpc, gammainc, gamma, zeta as mpzeta, pi as mppi, zetazero
mp.dps = 30
NC = 120
PS = PowerSeriesRing(QQ,'q',default_prec=NC+1); q = PS.gen()
E4 = eisenstein_series_qexp(4, NC+1, normalization='constant')
f16 = (E4 * delta_qexp(NC+1)).truncate_powerseries(NC+1)
a = [Integer(f16[n]) for n in range(NC+1)]
sig15 = [0]+[sigma(n,15) for n in range(1,NC+1)]
r = [Integer(0)]+[Integer(16320)*(sig15[n]-a[n])/Integer(3617) for n in range(1,NC+1)]
assert all(x in ZZ and x>=0 for x in r[1:]), "BW32 counts integer/nonneg"
print("ROOTLESS SKIP: r(norm 2) =", r[1], "  r(norm 4) =", r[2], " (kissing 146880:", r[2]==146880, ")")
twopi = 2*mppi
def completed(s, coeffs, w):
    s = mpc(s); tot = mpc(0)
    for n in range(1, NC+1):
        x = twopi*n
        tot += coeffs[n]*( x**(-s)*gammainc(s, x) + x**(s-w)*gammainc(w-s, x) )
    return tot
def Lf(s):  return completed(s, a, 16) / ((twopi)**(-mpc(s))*gamma(mpc(s)))
def Zbw(s):
    s = mpc(s)
    lam = completed(s, r, 16) - 1/s - 1/(16-s)
    return lam / ((twopi)**(-s)*gamma(s))
# validation in the convergent region
s0 = mpf(18)
print("validate L(18):", mp.nstr(Lf(s0).real,12), " direct:", mp.nstr(sum(mpf(a[n])/mpf(n)**18 for n in range(1,NC+1)),12))
lock0 = Lf(s0) + mpf(3617)/mpf(16320)*Zbw(s0)
print("validate LOCK at s=18:", mp.nstr(lock0.real,12), " zeta*zeta(s-15):", mp.nstr((mpzeta(s0)*mpzeta(s0-15)).real,12))
print()
print("THE 3617-LOCK AT ZETA ZEROS (32D, the vapor):")
for k in [1,2,3]:
    rho = zetazero(k)
    L = Lf(rho); Z = Zbw(rho)
    lock = L + mpf(3617)/mpf(16320)*Z
    print(f"  rho_{k}: |lock| = {mp.nstr(abs(lock),4)}   |lock|/|L| = {mp.nstr(abs(lock)/abs(L),4)}")
s_off = mpc(mpf("0.7"), zetazero(1).imag)
lock = Lf(s_off) + mpf(3617)/mpf(16320)*Zbw(s_off)
print(f"  CONTROL Re=0.7: |lock|/|L| = {mp.nstr(abs(lock)/abs(Lf(s_off)),4)}")
print()
print("ALSO the shifted-factor zeros: zeta(s-15)=0 at s = 15+rho: lock there too:")
rho15 = 15 + zetazero(1)
lock15 = Lf(rho15) + mpf(3617)/mpf(16320)*Zbw(rho15)
print(f"  s = 15+rho_1 (Re=15.5): |lock|/|L| = {mp.nstr(abs(lock15)/abs(Lf(rho15)),4)}")
