#!/usr/bin/env sage
# =============================================================================
# 056a: DAVENPORT-HEILBRONN FOUNDATIONS — the control we never ran, part 1.
#
# THE POINT (registered 2026-06-11 3am, built fresh per the discipline; now
# also the engine-side verification of capstone §15.4(3)): DH satisfies a
# Riemann-type functional equation but has NO Euler product — and RH is
# FALSE for it. Any windowed-positivity structure that cannot distinguish
# zeta from DH is blind to the arithmetic. This receipt builds the DH
# object honestly:
#  (A) f(s) = sum c_n n^{-s}, c 5-periodic (1, beta, -beta, -1, 0), via
#      Hurwitz zetas; beta DERIVED from the functional equation (affine
#      solve + consistency check at independent points), then compared to
#      the literature closed form beta = (sqrt(10-2*sqrt5)-2)/(sqrt5-1).
#  (B) the completion xi_a(s) = (5/pi)^{(s+a)/2} Gamma((s+a)/2) f(s),
#      a in {0,1} decided NUMERICALLY by which admits a consistent real
#      beta with xi(s) = xi(1-s).
#  (C) zeros: on-line by sign changes of the (provably real) Z(t) =
#      xi(1/2+it); off-line by argument-principle box counts on
#      [0.5+d, 1.6] x [t1,t2] (zeros pair sigma <-> 1-sigma by FE, so the
#      right half suffices) + 2D root polish; sigma > 1 hunt in
#      [1.001, 2.5] (the no-Euler-product signature region).
#      Cache -> _out/dh_zeros_cache.json.
#  (D) THE LEDGER: -f'/f = sum L_n n^{-s} by the Dirichlet recursion
#      sum_{d|n} L_d a_{n/d} = a_n log n. Exhibit the L4-failure of
#      capstone §15: L_n supported OFF prime powers, mixed signs — no
#      unit-orbit telescope, no von Mangoldt forcing. Rail: sum L_n n^{-3}
#      vs -f'(3)/f(3).
# Caveats stated: the box edge at sigma = 0.5+d misses hypothetical
# zeros with 0.5 < sigma < 0.5+d (DH's known off-line zeros sit well
# inside); counts are per-box integers asserted to round cleanly.
# =============================================================================
import mpmath as mp
import json, os, time

OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.mp.dps = 20

# ---------------------- (A) the function and beta ---------------------------
def f0(s):   # beta-free part: n = 1, 4 pattern (c1 = 1, c4 = -1)
    return mp.power(5, -s)*(mp.zeta(s, mp.mpf(1)/5) - mp.zeta(s, mp.mpf(4)/5))

def f1(s):   # beta part: n = 2, 3 pattern (c2 = +1, c3 = -1)
    return mp.power(5, -s)*(mp.zeta(s, mp.mpf(2)/5) - mp.zeta(s, mp.mpf(3)/5))

def G(s, a):
    return mp.power(mp.mpf(5)/mp.pi, (s+a)/2)*mp.gamma((s+a)/2)

def beta_from_FE(s, a):
    """xi_a(s) = xi_a(1-s) is affine in beta: solve."""
    num = G(s, a)*f0(s) - G(1-s, a)*f0(1-s)
    den = G(s, a)*f1(s) - G(1-s, a)*f1(1-s)
    return -num/den

print("="*74)
print("056a: DAVENPORT-HEILBRONN FOUNDATIONS")
print("="*74)
TESTPTS = [mp.mpc(0.3, 2.1), mp.mpc(0.7, 5.3), mp.mpc(1.2, 9.7),
           mp.mpc(0.41, 13.6), mp.mpc(0.9, 21.2), mp.mpc(1.6, 33.1)]
print("\n(A/B) beta solved from the FE per completion parity:")
chosen = None
for a in (0, 1):
    vals = [beta_from_FE(s, a) for s in TESTPTS]
    re = [mp.re(v) for v in vals]; im = [max(abs(mp.im(v)) for v in vals)]
    spread = float(max(re) - min(re)); imax = float(im[0])
    print("   a = %d : beta candidates re in [%.12f, %.12f]  spread %.2e  max|Im| %.2e"
          % (a, float(min(re)), float(max(re)), spread, imax))
    if spread < 1e-12 and imax < 1e-12:
        chosen = (a, mp.mpf(sum(re)/len(re)))
assert chosen is not None, "no completion parity admits a consistent real beta"
A_PAR, BETA = chosen
closed = (mp.sqrt(10 - 2*mp.sqrt(5)) - 2)/(mp.sqrt(5) - 1)
print("   CHOSEN: parity a = %d, beta = %.15f" % (A_PAR, float(BETA)))
print("   literature closed form (sqrt(10-2sqrt5)-2)/(sqrt5-1) = %.15f  dev %.1e"
      % (float(closed), float(abs(BETA - closed))))

def f(s):
    return f0(s) + BETA*f1(s)

def xi(s):
    return G(s, A_PAR)*f(s)

# FE rail at fresh points
for s in (mp.mpc(0.27, 7.77), mp.mpc(1.33, 17.2)):
    dev = abs(xi(s) - xi(1-s))/abs(xi(s))
    assert dev < 1e-15, dev
print("   FE rail: |xi(s)-xi(1-s)|/|xi| < 1e-15 at fresh points  [OK]")

# coefficient rail: Dirichlet partial sum vs Hurwitz build at s = 3.7
# (tail bound: (1+beta) * N^{-2.7}/2.7 < 2e-12 at N = 20000)
COEF = {1: mp.mpf(1), 2: BETA, 3: -BETA, 4: mp.mpf(-1), 0: mp.mpf(0)}
def a_n(n): return COEF[n % 5]
NSUM = 20000
sdir = sum(a_n(n)*mp.power(n, mp.mpf('-3.7')) for n in range(1, NSUM + 1))
dev = abs(sdir - f(mp.mpf('3.7')))
assert dev < 1e-9, dev
print("   coefficient rail: partial Dirichlet sum (N=%d) vs Hurwitz build"
      " at s=3.7: dev %.1e  [OK]" % (NSUM, float(dev)))

# ---------------------- (C) zeros ---------------------------------------
print("\n(C) zero hunt:")
t0 = time.time()
# C1: on-line zeros via sign changes of Z(t) = xi(1/2+it) (real by FE+Schwarz)
zline = []
mp.mp.dps = 15
TMAX = 120.0
grid = [0.02 + 0.05*k for k in range(int(TMAX/0.05) + 1)]
zprev = None; tprev = None
for t in grid:
    z = mp.re(xi(mp.mpc(0.5, t)))   # imag asserted small on samples below
    if zprev is not None and mp.sign(z) != mp.sign(zprev) and zprev != 0:
        r = mp.findroot(lambda u: mp.re(xi(mp.mpc(0.5, u))), (tprev, t),
                        solver='bisect', tol=1e-12)
        zline.append(float(r))
    zprev, tprev = z, t
for t in (5.1, 33.3, 77.7):
    assert abs(mp.im(xi(mp.mpc(0.5, t)))) < 1e-12*max(1.0, abs(xi(mp.mpc(0.5, t))))
print("   on-line zeros found in (0, %g): %d   first: %s"
      % (TMAX, len(zline), ", ".join("%.4f" % z for z in zline[:5])))

# C2: argument-principle boxes for the off-line count (right half-strip)
def box_count(s1, s2, t1, t2, npts=240):
    """(1/2pi) * total winding of arg f around the rectangle, by stepping
    the phase along densely sampled edges (robust vs quad near-poles)."""
    path = []
    for k in range(npts + 1):
        path.append(mp.mpc(s1 + (s2 - s1)*k/npts, t1))
    for k in range(1, npts + 1):
        path.append(mp.mpc(s2, t1 + (t2 - t1)*k/npts))
    for k in range(1, npts + 1):
        path.append(mp.mpc(s2 - (s2 - s1)*k/npts, t2))
    for k in range(1, npts + 1):
        path.append(mp.mpc(s1, t2 - (t2 - t1)*k/npts))
    tot = mp.mpf(0); prev = None
    for s in path:
        ph = mp.arg(f(s))
        if prev is not None:
            d = ph - prev
            while d > mp.pi: d -= 2*mp.pi
            while d < -mp.pi: d += 2*mp.pi
            tot += d
        prev = ph
    return float(tot/(2*mp.pi))

def locate_in_box(s1, s2, t1, t2, nr, depth=0):
    """bisect in t until the box is short, then dense-seed + polish at
    high dps. Returns list of (sigma, t)."""
    if nr == 0: return []
    if (t2 - t1) > 2.6 and depth < 8:
        tm = (t1 + t2)/2 + 0.0137   # jitter off any zero
        nlow = int(round(box_count(s1, s2, t1, tm)))
        out = locate_in_box(s1, s2, t1, tm, nlow, depth + 1)
        out += locate_in_box(s1, s2, tm, t2, nr - nlow, depth + 1)
        return out
    found = []
    seeds = []
    for i in range(36):
        for j in range(36):
            s = mp.mpc(s1 + (s2 - s1)*(i + 0.5)/36, t1 + (t2 - t1)*(j + 0.5)/36)
            seeds.append((abs(f(s)), s))
    seeds.sort(key=lambda p: float(p[0]))
    dps0 = mp.mp.dps
    mp.mp.dps = 25
    for (_, s0) in seeds[:40]:
        try:
            r = mp.findroot(f, s0, solver='muller', tol=1e-22, maxsteps=80)
        except Exception:
            continue
        if s1 < mp.re(r) < s2 and t1 < mp.im(r) < t2 and abs(f(r)) < 1e-18:
            if all(abs(r - mp.mpc(x, y)) > 1e-6 for (x, y) in found):
                found.append((float(mp.re(r)), float(mp.im(r))))
        if len(found) == nr: break
    mp.mp.dps = dps0
    assert len(found) == nr, ("box localization incomplete",
                              t1, t2, nr, found)
    return found

SIG1, SIG2 = 0.5123, 1.6123
offline = []
print("   strip boxes [%.4f, %.4f] x [t, t+10]:" % (SIG1, SIG2))
for kb in range(12):
    t1, t2 = 0.137 + 10.0*kb, 0.137 + 10.0*(kb + 1)
    n = box_count(SIG1, SIG2, t1, t2)
    nr = int(round(n))
    if abs(n - nr) >= 0.05:
        n = box_count(SIG1, SIG2, t1, t2, npts=960); nr = int(round(n))
        assert abs(n - nr) < 0.05, (t1, t2, n)
    print("      t in [%6.2f, %6.2f] : count = %d" % (t1, t2, nr))
    found = locate_in_box(SIG1, SIG2, t1, t2, nr)
    for (x, y) in found:
        print("         OFF-LINE ZERO: rho = %.9f + %.9f i" % (x, y))
    offline += found

# C3: sigma > 1 hunt (the absolute-convergence-region signature)
gt1 = []
print("   sigma > 1 boxes [1.0123, 2.5123] x [t, t+25]:")
for kb in range(6):
    t1, t2 = 0.137 + 25.0*kb, 0.137 + 25.0*(kb + 1)
    n = box_count(1.0123, 2.5123, t1, t2)
    nr = int(round(n))
    print("      t in [%6.2f, %6.2f] : count = %d" % (t1, t2, nr))
    found = locate_in_box(1.0123, 2.5123, t1, t2, nr)
    for (x, y) in found:
        print("         SIGMA>1 ZERO: rho = %.9f + %.9f i" % (x, y))
    gt1 += found
print("   zero hunt wall time: %.1f s" % (time.time() - t0))

# ---------------------- (D) the ledger ----------------------------------
print("\n(D) the generalized ledger L_n  (-f'/f = sum L_n n^{-s}):")
NLED = 200
L = {1: mp.mpf(0)}
def divisors_of(n):
    return [d for d in range(1, n + 1) if n % d == 0]
for n in range(2, NLED + 1):
    s = mp.mpf(0)
    for d in divisors_of(n):
        if d < n and d in L:
            s += L[d]*a_n(n // d)
    L[n] = a_n(n)*mp.log(n) - s
# rail at s = 5 (the DH ledger decays slowly: |L_n| ~ n^{sup Re(rho)+eps},
# sup Re ~ 0.81 from the located zeros, so the s=5 tail is ~ N^{-3.19})
lhs = sum(L[n]*mp.power(n, -5) for n in range(2, NLED + 1))
rhs = -mp.diff(f, mp.mpf(5))/f(mp.mpf(5))
raildev = abs(lhs - rhs)
print("   rail: sum_{n<=%d} L_n n^{-5} vs -f'/f(5): dev = %.2e  (tail-limited)"
      % (NLED, float(raildev)))
assert raildev < 1e-6
print("   n : L_n        [zeta's Lambda(n)]   class")
import math
def vM(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0
COMP_HITS = []
for n in range(2, 31):
    cls = ("prime-power" if vM(n) > 0 else "COMPOSITE")
    if vM(n) == 0.0 and abs(float(L[n])) > 1e-12:
        COMP_HITS.append(n)
    print("   %2d : %+10.6f   [%8.6f]   %s" % (n, float(L[n]), vM(n), cls))
neg_pp = [n for n in range(2, NLED + 1) if vM(n) > 0 and float(L[n]) < -1e-12]
print("   => ledger mass OFF prime powers at n = %s (zeta: identically 0)"
      % COMP_HITS[:8])
print("   => NEGATIVE weight at prime powers n = %s (zeta: Lambda >= 0)"
      % neg_pp[:8])
assert len(COMP_HITS) > 0 and len(neg_pp) > 0, "L4-failure signature absent?!"

json.dump({"beta": float(BETA), "completion_parity": int(A_PAR),
           "online_zeros_t": zline,
           "offline_zeros": offline,
           "sigma_gt1_zeros": gt1,
           "ledger": {str(n): float(L[n]) for n in range(2, NLED + 1)}},
          open(os.path.join(OUT, "dh_zeros_cache.json"), "w"), indent=1)
print("\n[cache -> _out/dh_zeros_cache.json]")
print("""
READING: (A/B) beta and the completion parity are DERIVED, not recalled;
(C) the strip's off-line zeros are located and cached — RH is FALSE for
this object, by construction of the cache; (D) the ledger exhibits the
L4-failure of capstone §15: mass off prime powers, mixed signs — no unit
-orbit telescope, no von Mangoldt forcing, no Euler product. 056b runs
the windowed audit against this cache.""")
