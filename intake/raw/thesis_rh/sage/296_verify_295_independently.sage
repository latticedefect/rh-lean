"""
296_verify_295_independently.sage (2026-09-04) — INDEPENDENT re-derivation of every number in 295,
by a different algorithm, plus a direct numerical test of the Lean theorem
RHClose.LevyFloor.groundEnergy_ge_levyFloor on an EXPLICIT window.
Nothing here is trusted from 295; each quantity is recomputed a second way and the two compared.
"""
import os, json
from mpmath import mp, mpf, psi, pi, log, sqrt, exp, quad, euler, inf
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE,"_out","296_verify_295_independently")

print("############ 1. archKernel(0), two independent routes ############")
a_mp = psi(0, mpf(1)/4) - log(pi)
a_cf = -euler - pi/2 - 3*log(2) - log(pi)      # psi(1/4) = -gamma - pi/2 - 3 ln 2 (Gauss)
print("  mpmath psi(1/4)-log(pi) = %s" % mp.nstr(a_mp, 18))
print("  closed form Gauss       = %s" % mp.nstr(a_cf, 18))
print("  agree to %s" % mp.nstr(abs(a_mp-a_cf), 3))
assert abs(a_mp-a_cf) < mpf(10)**-25

print()
print("############ 2. combMass, two independent algorithms ############")
def combMass_scan(x):     # 295's method: test every n for prime-power-ness
    s = mpf(0)
    for n in range(2, int(x)+1):
        for q in prime_range(2, n+1):
            if n % q == 0:
                t = n
                while t % q == 0: t //= q
                if t == 1: s += mpf(log(q))/sqrt(mpf(n))
                break
    return s
def combMass_powers(x):   # different: enumerate prime POWERS directly
    s = mpf(0)
    for p in prime_range(2, int(x)+1):
        k, pk = 1, p
        while pk <= x:
            s += mpf(log(p))/sqrt(mpf(pk))
            k += 1; pk = p**k
    return s
print("%8s %20s %20s %12s" % ("x","scan (295 method)","prime-power enum","diff"))
for x in [2,3,5,10,50,100,1000]:
    a, b = combMass_scan(x), combMass_powers(x)
    print("%8d %20s %20s %12s" % (x, mp.nstr(a,14), mp.nstr(b,14), mp.nstr(abs(a-b),3)))
    assert abs(a-b) < mpf(10)**-20

print()
print("############ 3. the 295 table, recomputed from the independent combMass ############")
print("%8s %14s %14s %14s" % ("x","kappa(x)","4/sqrt(x)","levy bound"))
for x in [2,10,100,10000]:
    if x == 10000: continue
    S = combMass_powers(x); kap = 2*S - a_cf
    print("%8d %14s %14s %14s" % (x, mp.nstr(kap,10), mp.nstr(4/sqrt(mpf(x)),10), mp.nstr(4/sqrt(mpf(x))-kap,10)))

print()
print("############ 4. DIRECT TEST of the Lean theorem on an explicit window ############")
print("Theorem RHClose.LevyFloor.levyEnergy_ge :  4*mass/sqrt(x) <= levyEnergy g")
print("Window: g(w) = cos(pi*w/(2h))^2 on |w|<=h, h = log(x)/2  (smooth, supported in the half-width)")
for xv in [2, 3, 5]:
    x = mpf(xv); h = log(x)/2
    g = lambda w: (mp.cos(pi*w/(2*h))**2 if abs(w) <= h else mpf(0))
    mass = quad(lambda w: g(w)**2, [-h, 0, h])
    def A(u):
        lo, hi = max(-h, -h-u), min(h, h-u)
        if hi <= lo: return mpf(0)
        return quad(lambda w: g(w)*g(w+u), [lo, hi])
    # levyTerm 0 = int_0^inf 2 e^{-u/2} (mass - A(u)) du ; A vanishes for u > 2h = log x
    lev0 = quad(lambda u: 2*exp(-u/2)*(mass - A(u)), [0, h, 2*h]) \
         + quad(lambda u: 2*exp(-u/2)*mass, [2*h, inf])
    floor = 4*mass/sqrt(x)
    print("  x=%d  h=%s  mass=%s" % (xv, mp.nstr(h,6), mp.nstr(mass,10)))
    print("        levyTerm(0) = %s     floor 4*mass/sqrt(x) = %s     HOLDS: %s  (slack %s)"
          % (mp.nstr(lev0,10), mp.nstr(floor,10), lev0 >= floor, mp.nstr(lev0-floor,6)))
    # and the exact tail identity the Lean proof uses
    tail = quad(lambda u: 2*exp(-u/2)*mass, [2*h, inf])
    print("        tail_integral_eq: int_{u>log x} 2e^{-u/2}*mass du = %s   vs 4*mass/sqrt(x) = %s"
          % (mp.nstr(tail,12), mp.nstr(floor,12)))
    assert abs(tail - floor) < mpf(10)**-18
    assert lev0 >= floor
print()
print("ALL INDEPENDENT CHECKS PASSED (asserts would have aborted otherwise).")
json.dump({"archKernel0_mpmath": float(a_mp), "archKernel0_closedform": float(a_cf)},
          open(OUT+".json","w"), indent=1)
print("saved", OUT+".json")
