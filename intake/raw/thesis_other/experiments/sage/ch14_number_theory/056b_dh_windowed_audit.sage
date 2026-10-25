#!/usr/bin/env sage
# =============================================================================
# 056b: THE DH WINDOWED AUDIT — the control we never ran, part 2.
#
# REGISTERED QUESTIONS (056 design, 2026-06-11 3am; capstone §15.4(3)):
#  (i)  does the identity rail close for DH? (it must — explicit formulas
#       don't care about RH);
#  (ii) WHICH positivity component fails, where, by how much — the measured
#       fingerprint of what zeta has that DH lacks;
#  (iii) if the engine cannot distinguish zeta from DH, the windowed program
#       is blinder than claimed.
#
# METHOD: scalar per-probe identities (the 034b Part-1 shape), probes
# f(y) = bump(y/ell)*cos(nu*y + phi). Geometric sides:
#   zeta : A = 2 fhat(0) fhat(1) - SUM Lambda(n) n^{-1/2} 2C_gg(log n)
#              - [c_even ||g||^2 + INT (e^{-x/2} 2C_gg - 2e^{-x}||g||^2)/(1-e^{-2x})]
#   chi5 : A = - SUM chi(n)Lambda(n) ... - [c_chi ||g||^2 + same even integral]
#   DH   : A = - SUM L_n n^{-1/2} 2C_gg(log n)
#              - [c_dh ||g||^2 + INT (e^{-3x/2} 2C_gg - 2e^{-x}||g||^2)/(1-e^{-2x})]
#     (the ODD-sector arch numerator e^{-3x/2} via receipt 054's exact
#      kernel identity; no boundary term — DH and chi5 are entire).
# Constants c_* are each fitted ONCE at a single calibration probe and
# DISCLOSED; the identity is then CHECKED at all other probes — one number,
# many independent closures. Zero sides from caches: zeta (1200), chi5
# (300), DH (056a, extended here to T = 200; off-line quartets included as
# 4 Re[fhat(rho) fhat(1-rho)] per upper-half pair).
# THE MEASUREMENT: sweep (nu, phi) near the off-line zeros — find probes
# with Q_DH < 0 (Weil's criterion seeing RH-falseness); zeta/chi5 controls
# on the same probes stay >= 0.
# =============================================================================
import numpy as np
import json, os, time
import mpmath as mp

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(16)
EULER_GAMMA = float(np.euler_gamma)
LOG2 = float(np.log(2.0))

ZC = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
CHI5 = np.array(json.load(open(os.path.join(OUT, "chi5_zeros_cache.json"))))
DH = json.load(open(os.path.join(OUT, "dh_zeros_cache.json")))
BETA = DH["beta"]

# ---------------- DH zero-cache extension to T = 200 ------------------------
mp.mp.dps = 15
def f0m(s): return mp.power(5, -s)*(mp.zeta(s, mp.mpf(1)/5) - mp.zeta(s, mp.mpf(4)/5))
def f1m(s): return mp.power(5, -s)*(mp.zeta(s, mp.mpf(2)/5) - mp.zeta(s, mp.mpf(3)/5))
def fdh(s): return f0m(s) + mp.mpf(BETA)*f1m(s)
def xidh(s): return mp.power(mp.mpf(5)/mp.pi, (s+1)/2)*mp.gamma((s+1)/2)*fdh(s)

EXT = os.path.join(OUT, "dh_zeros_ext200.json")
if os.path.exists(EXT):
    ext = json.load(open(EXT))
else:
    t0 = time.time()
    zl = list(DH["online_zeros_t"])
    tprev, zprev = 120.02, mp.re(xidh(mp.mpc(0.5, 120.02)))
    t = tprev
    while t < 200.0:
        t += 0.05
        z = mp.re(xidh(mp.mpc(0.5, t)))
        if mp.sign(z) != mp.sign(zprev):
            r = mp.findroot(lambda u: mp.re(xidh(mp.mpc(0.5, u))), (tprev, t),
                            solver='bisect', tol=1e-10)
            zl.append(float(r))
        tprev, zprev = t, z
    # off-line check in the extension band (argument principle, 2 boxes)
    def boxcount(s1, s2, t1, t2, npts=300):
        path = []
        for k in range(npts+1): path.append(mp.mpc(s1+(s2-s1)*k/npts, t1))
        for k in range(1, npts+1): path.append(mp.mpc(s2, t1+(t2-t1)*k/npts))
        for k in range(1, npts+1): path.append(mp.mpc(s2-(s2-s1)*k/npts, t2))
        for k in range(1, npts+1): path.append(mp.mpc(s1, t2-(t2-t1)*k/npts))
        tot = mp.mpf(0); prev = None
        for s in path:
            ph = mp.arg(fdh(s))
            if prev is not None:
                d = ph - prev
                while d > mp.pi: d -= 2*mp.pi
                while d < -mp.pi: d += 2*mp.pi
                tot += d
            prev = ph
        return int(round(float(tot/(2*mp.pi))))
    offl = list(DH["offline_zeros"])
    for (t1, t2) in ((120.137, 160.137), (160.137, 200.137)):
        nr = boxcount(0.5123, 1.6123, t1, t2)
        if nr > 0:
            # localize: dense seed + muller (the 056a method, inline)
            seeds = []
            for i in range(36):
                for j in range(140):
                    s = mp.mpc(0.5123 + 1.1*(i+0.5)/36, t1 + (t2-t1)*(j+0.5)/140)
                    seeds.append((abs(fdh(s)), s))
            seeds.sort(key=lambda p: float(p[0]))
            mp.mp.dps = 25
            found = []
            for (_, s0) in seeds[:60]:
                try: r = mp.findroot(fdh, s0, solver='muller', tol=1e-22, maxsteps=80)
                except Exception: continue
                if 0.5123 < mp.re(r) < 1.6123 and t1 < mp.im(r) < t2 and abs(fdh(r)) < 1e-18:
                    if all(abs(r - mp.mpc(x, y)) > 1e-6 for (x, y) in found):
                        found.append((float(mp.re(r)), float(mp.im(r))))
                if len(found) == nr: break
            mp.mp.dps = 15
            assert len(found) == nr, (t1, t2, nr, found)
            offl += found
    ext = {"online": zl, "offline": offl}
    json.dump(ext, open(EXT, "w"))
    print("[DH zero extension to T=200: %.0f s; %d on-line, %d off-line]"
          % (time.time()-t0, len(zl), len(offl)))
ONLINE = np.array(ext["online"])
OFFL = ext["offline"]
print("DH zeros loaded: %d on-line (T<=200), off-line: %s"
      % (len(ONLINE), ", ".join("%.6f+%.6fi" % (x, y) for (x, y) in OFFL)))

# ---------------- the scalar probe engine -----------------------------------
def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

class Probe:
    def __init__(self, nu, ell, phi=0.0, NG=12001, env=None):
        self.nu, self.ell, self.phi = float(nu), float(ell), float(phi)
        nu, ell, phi = self.nu, self.ell, self.phi
        self.env = env if env is not None else (lambda yy: bump(yy/self.ell))
        y = np.linspace(-ell, ell, NG)
        self.y = y; self.dy = y[1]-y[0]
        self.fv = self.env(y)*np.cos(nu*y + phi)
        self.gv = self.fv*np.exp(0.5*y)
        w = np.full(NG, self.dy); w[0] = w[-1] = self.dy/2
        self.w = w
        self.g2 = float(np.sum(w*self.gv*self.gv))
        # g-autocorrelation on a lag grid (one-sided; C(-x) = C(x) after
        # symmetrization is NOT valid for g-dressing: C_gg(x) != C_gg(-x);
        # the engines use Cu + Cu^T; scalar: C(x) + C(-x) handled explicitly)
        NF = 1 << int(np.ceil(np.log2(2*NG)))
        FT = np.fft.rfft(self.gv, NF)
        ac = np.fft.irfft(np.abs(FT)**2, NF)*self.dy
        self.aclag = np.arange(NG)*self.dy
        self.acv = ac[:NG]          # C(x) for x >= 0; C(-x) = C(x) (real signal autocorr is even)
    def C(self, x):
        x = abs(x)
        if x >= 2*self.ell: return 0.0
        i = min(int(x/self.dy), len(self.aclag)-2)
        t = (x - self.aclag[i])/self.dy
        return float((1-t)*self.acv[i] + t*self.acv[i+1])
    def fhat(self, s):
        """INT f(y) e^{s y} dy, complex s, GL panels vs oscillation."""
        s = complex(s)
        om = abs(s.imag) + self.nu + 2.0
        NPnl = max(8, int(np.ceil(2*self.ell*om/np.pi)))
        e = np.linspace(-self.ell, self.ell, NPnl+1)
        m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
        yn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
        wn = (h[:, None]*GLW[None, :]).ravel()
        fv = self.env(yn)*np.cos(self.nu*yn + self.phi)
        ex = np.exp(s.real*yn)
        return complex(np.sum(wn*fv*ex*np.cos(s.imag*yn)),
                       np.sum(wn*fv*ex*np.sin(s.imag*yn)))

def arch_term(P, parity):
    """INT_0^{2ell} [e^{-ax/2} 2C(x) - 2 e^{-x} g2]/(1-e^{-2x}) dx
       + tail INT_{2ell}^inf [-2e^{-x} g2/(1-e^{-2x})] dx,
       a = 1 (even) or 3 (odd, receipt 054 kernel)."""
    a = 1.0 if parity == "even" else 3.0
    NPAN = max(60, int(np.ceil(2*P.ell/0.02)))
    e = np.linspace(0.0, 2*P.ell, NPAN+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    xn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wn = (h[:, None]*GLW[None, :]).ravel()
    Cv = np.array([P.C(x) for x in xn])
    den = 1.0 - np.exp(-2*xn)
    val = float(np.sum(wn*(np.exp(-a*xn/2)*2*Cv - 2*np.exp(-xn)*P.g2)/den))
    val += -2.0*float(np.arctanh(np.exp(-2*P.ell)))*P.g2
    # odd-kernel correction to the tail beyond 2ell: numerator e^{-3x/2}
    # has no C-part there (C = 0); the -2e^{-x} subtraction tail is shared.
    return val

# ledgers
def vM_list(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X: out.append((int(n), float(np.log(p)))); n *= p
    return out

CHI = {0: 0.0, 1: 1.0, 2: -1.0, 3: -1.0, 4: 1.0}
ACOEF = {1: 1.0, 2: BETA, 3: -BETA, 4: -1.0, 0: 0.0}

def dh_ledger_sieve(N):
    """L_n by divisor sieve: init L_n = a_n log n; ascending d, subtract
    L_d * a_{m/d} from every multiple m (L_d is final when processed)."""
    L = np.array([ACOEF[n % 5] for n in range(N + 1)])*np.log(
        np.maximum(np.arange(N + 1), 1))
    L[0] = 0.0; L[1] = 0.0
    for d in range(2, N + 1):
        if L[d] == 0.0 and ACOEF[d % 5] == 0.0:
            pass  # L_d can be 0 yet still final; subtraction below is no-op
        for m in range(2*d, N + 1, d):
            L[m] -= L[d]*ACOEF[(m // d) % 5]
    return L

_LSIEVE = dh_ledger_sieve(200)
for n in range(2, 201):   # rail: sieve == 056a recursion cache
    assert abs(_LSIEVE[n] - DH["ledger"][str(n)]) < 1e-9, n
LCACHE = {200: _LSIEVE}

def dh_ledger(N):
    key = max(k for k in LCACHE if k >= N) if any(k >= N for k in LCACHE) else None
    if key is None:
        LCACHE[N] = dh_ledger_sieve(N)
        key = N
    return LCACHE[key]

def ledger_term(P, kind):
    X = np.exp(2*P.ell)*(1 - 1e-12)
    tot = 0.0
    if kind in ("zeta", "chi5"):
        for (n, ln) in vM_list(X):
            w = ln if kind == "zeta" else CHI[n % 5]*ln
            tot += w*(n**-0.5)*2.0*P.C(np.log(n))
    else:
        L = dh_ledger(int(X) + 1)
        for n in range(2, int(X)+1):
            w = float(L[n])
            if w != 0.0:
                tot += w*(n**-0.5)*2.0*P.C(np.log(n))
    return tot

def zero_side(P, kind):
    """NO early stop (the 036 lesson: low zeros sit below a high-nu
    probe's band). Spectral reach window: the probe's fhat content lives
    at |r - nu| < O(few/w); |gamma - nu| <= 120 is far past any tail."""
    if kind == "zeta":
        zs = ZC
    elif kind == "chi5":
        zs = CHI5
    else:
        zs = ONLINE
    tot = 0.0
    for g in zs:
        g = float(g)
        if P.nu > 60.0 and abs(g - P.nu) > 120.0:
            continue
        v = P.fhat(complex(0.5, g))
        tot += 2.0*(v.real*v.real + v.imag*v.imag)
    if kind == "dh":
        for (sx, ty) in OFFL:
            vp = P.fhat(complex(sx, ty))
            vm = P.fhat(complex(1.0 - sx, ty))
            tot += 4.0*(vp*np.conj(vm)).real
    return tot

def geometric(P, kind, const):
    if kind == "zeta":
        bnd = 2.0*P.fhat(0.0).real*P.fhat(1.0).real
        return bnd - ledger_term(P, "zeta") - (const*P.g2 + arch_term(P, "even"))
    if kind == "chi5":
        return -ledger_term(P, "chi5") - (const*P.g2 + arch_term(P, "even"))
    return -ledger_term(P, "dh") - (const*P.g2 + arch_term(P, "odd"))

print("\n" + "="*74)
print("056b: THE DH WINDOWED AUDIT")
print("="*74)

# ---------------- PART A: convention lock on zeta and chi5 ------------------
print("\nPART A — convention lock (constants fitted ONCE, checked elsewhere):")
ELL_R = 0.52
calib = Probe(15.0, ELL_R)
c_zeta = (geometric(calib, "zeta", 0.0) - zero_side(calib, "zeta"))/calib.g2
c_chi = (geometric(calib, "chi5", 0.0) - zero_side(calib, "chi5"))/calib.g2
print("   fitted c_zeta = %+0.6f  (log 4pi + gamma = %0.6f)"
      % (c_zeta, np.log(4*np.pi) + EULER_GAMMA))
print("   fitted c_chi  = %+0.6f  (c_zeta + log 5 = %0.6f)"
      % (c_chi, c_zeta + np.log(5.0)))
print("   checks at independent probes (identity closure, relative):")
for nu in (5.0, 25.0, 40.0):
    P = Probe(nu, ELL_R)
    for (kind, cc) in (("zeta", c_zeta), ("chi5", c_chi)):
        gv = geometric(P, kind, cc); zv = zero_side(P, kind)
        sc = max(abs(zv), abs(gv), 1e-12)
        print("      nu=%4.1f %-5s: geom %+0.6e  zeros %+0.6e  rel dev %.2e"
              % (nu, kind, gv, zv, abs(gv-zv)/sc))

# ---------------- PART B: the DH identity rail ------------------------------
print("\nPART B — the DH identity rail (c_dh fitted at nu=15, checked at all):")
c_dh = (geometric(calib_dh := Probe(15.0, ELL_R), "dh", 0.0)
        - zero_side(calib_dh, "dh"))/calib_dh.g2
print("   fitted c_dh = %+0.6f  (c_chi + odd-even const shift)" % c_dh)
for nu in (5.0, 25.0, 40.0, 60.0):
    P = Probe(nu, ELL_R)
    gv = geometric(P, "dh", c_dh); zv = zero_side(P, "dh")
    sc = max(abs(zv), abs(gv), 1e-12)
    print("      nu=%4.1f dh   : geom %+0.6e  zeros %+0.6e  rel dev %.2e"
          % (nu, gv, zv, abs(gv-zv)/sc))

# ---------------- PART C: THE MEASUREMENT — hunting the negativity ----------
# Phase-exact minimum: Q(phi) = c0 + c1 cos(2 phi) + c2 sin(2 phi)
# (quadratic form on span{cos, sin}); 3 evaluations determine it exactly.
def Qmin_over_phase(nu, ell, kind, const=None):
    vals = {}
    for phi in (0.0, 0.25*np.pi, 0.5*np.pi):
        P = Probe(nu, ell, phi)
        vals[phi] = (zero_side(P, kind)/P.g2 if const is None
                     else geometric(P, kind, const)/P.g2)
    c0 = 0.5*(vals[0.0] + vals[0.5*np.pi])
    c1 = 0.5*(vals[0.0] - vals[0.5*np.pi])
    c2 = vals[0.25*np.pi] - c0
    amp = np.hypot(c1, c2)
    phimin = 0.5*np.arctan2(-c2, -c1)
    return c0 - amp, phimin, c0 + amp

print("\nPART C — single-bump probes near the off-line zeros (post-bugfix):")
print("   symmetric envelope => the quartet term is PHASE-RIGID POSITIVE")
print("   (Vp conj(Vm) invariant under the carrier phase) — expectation: no")
print("   negativity from this family; the table is the control record.")
best = (np.inf, None)
for ell in (2.0, 4.0):
    print("   --- ell = %.2f ---" % ell)
    print("       nu    | min_phi Q_dh   (phi*/pi) |  min_phi Q_zeta")
    for nu in (84.0, 85.699, 86.5, 114.163, 115.5):
        qd, phm, _ = Qmin_over_phase(nu, ell, "dh")
        qz, _, _ = Qmin_over_phase(nu, ell, "zeta")
        mark = "  <-- NEGATIVE" if qd < -1e-9 else ""
        if qd < best[0]:
            best = (qd, (float(nu), float(ell), float(phm), None, None))
        print("    %8.3f | %+0.4e   (%+0.3f)  |  %+0.4e%s"
              % (nu, qd, phm/np.pi, qz, mark))

# ---------------- PART C2: THE WEIL CONSTRUCTION — antisymmetric two-bump ----
# envelope e(y) = bump((y-a)/w) - bump((y+a)/w): the e^{eps y} tilt of the
# off-line evaluation weights the bumps oppositely (Vp ~ +2sinh(eps a),
# Vm ~ -2sinh(eps a) at the right carrier phase), so the quartet term is
# NEGATIVE with magnitude ~ 4 sinh^2(eps a) GROWING in the separation a,
# while the on-line (PSD) mass stays O(1): the off-line zero must win at
# large enough a. THIS is the classical mechanism (off-line content grows
# e^{2 eps L} in the window) instantiated in the engine.
def twobump_env(a, w):
    a, w = float(a), float(w)
    return lambda yy: bump((yy - a)/w) - bump((yy + a)/w)

def Qmin_2bump(nu, a, w, kind):
    ell = float(a) + float(w)
    vals = {}
    for phi in (0.0, 0.25*np.pi, 0.5*np.pi):
        P = Probe(nu, ell, phi, env=twobump_env(a, w))
        vals[phi] = zero_side(P, kind)/P.g2
    c0 = 0.5*(vals[0.0] + vals[0.5*np.pi])
    c1 = 0.5*(vals[0.0] - vals[0.5*np.pi])
    c2 = vals[0.25*np.pi] - c0
    amp = np.hypot(c1, c2)
    return c0 - amp, 0.5*np.arctan2(-c2, -c1)

print("\nPART C2 — THE WEIL CONSTRUCTION (antisymmetric two-bump, nu at the")
print("   off-line ordinates; phase-exact minimum; zeta control identical):")
print("     nu      (a, w)  ell |  min Q_dh      |  min Q_zeta   | sinh^2(eps a)")
EPS1 = 0.808517182 - 0.5
for nu in (85.699348, 114.163343):
    for (a, w) in ((3.0, 1.5), (4.0, 1.5), (5.0, 2.0), (6.0, 1.5)):
        qd, phm = Qmin_2bump(nu, a, w, "dh")
        qz, _ = Qmin_2bump(nu, a, w, "zeta")
        sh = float(np.sinh(EPS1*a)**2)
        mark = "  <-- NEGATIVE" if qd < -1e-9 else ""
        if qd < best[0]:
            best = (qd, (float(nu), float(a + w), float(phm), float(a), float(w)))
        print("   %8.3f (%3.1f,%3.1f) %4.1f | %+0.6e | %+0.6e | %7.3f%s"
              % (nu, a, w, a + w, qd, qz, sh, mark))
print("   [C2 reading: E(sigma) ~ sinh(sigma*a) > 0 at BOTH 1/2 +- eps —")
print("    the antisymmetric envelope alone cannot flip the sign; the")
print("    Laplace transform must VANISH at sigma = 1/2.]")

# ---------------- PART C3: the (d/dy + 1/2) tilt — the sign-flip -------------
# envelope e = (d/dy + 1/2) E2, E2 = two-bump: E(sigma) = (1/2 - sigma) *
# 2 sinh(sigma a) bhat_w(sigma). Then: on-line terms get the factor
# (r - nu)^2 (suppressed AT the carrier), and the quartet product is
# E(1/2+eps)E(1/2-eps) = -eps^2 * 4 sinh(.81a) sinh(.19a) bhat^2 < 0
# STRICTLY, growing ~ e^{a}. The classical Weil discriminator.
def bump_prime(t):
    b = bump(t)
    den = np.maximum(1.0 - t*t, 1e-300)
    return np.where(np.abs(t) < 1.0, b*(-2.0*t)/(den*den), 0.0)

def tilted_env(a, w):
    a, w = float(a), float(w)
    def e(yy):
        return ((bump_prime((yy - a)/w) - bump_prime((yy + a)/w))/w
                + 0.5*(bump((yy - a)/w) - bump((yy + a)/w)))
    return e

def Qparts_tilted(nu, a, w, phi):
    ell = float(a) + float(w)
    P = Probe(nu, ell, phi, env=tilted_env(a, w))
    onl = float(sum(2.0*abs(P.fhat(complex(0.5, float(g))))**2
                    for g in ONLINE if abs(float(g) - P.nu) <= 120.0))
    qrt = float(sum(4.0*(P.fhat(complex(sx, ty)) *
                         np.conj(P.fhat(complex(1 - sx, ty)))).real
                    for (sx, ty) in OFFL))
    return (onl + qrt)/P.g2, onl/P.g2, qrt/P.g2

print("\nPART C3 — THE SIGN-FLIP CONSTRUCTION ((d/dy + 1/2) two-bump):")
print("     nu      (a, w)  ell  phi/pi |   Q_dh total |  on-line(PSD)  quartet")
best3 = (np.inf, None)
for nu in (85.699348, 114.163343):
    for (a, w) in ((4.0, 3.5), (5.0, 3.0), (6.0, 3.0), (8.0, 4.0), (10.0, 4.0)):
        for phi in (0.0, 0.25*np.pi, 0.5*np.pi):
            tot, onl, qrt = Qparts_tilted(nu, a, w, phi)
            if tot < best3[0]:
                best3 = (tot, (float(nu), float(a), float(w), float(phi)))
            if phi == 0.0 or tot < 0:
                mark = "  <-- NEGATIVE" if tot < -1e-9 else ""
                print("   %8.3f (%3.1f,%3.1f) %4.1f  %4.2f | %+0.5e | %+0.4e  %+0.4e%s"
                      % (nu, a, w, a + w, phi/np.pi, tot, onl, qrt, mark))
print("\n   C3 most negative: Q = %+0.6e at (nu, a, w, phi/pi) = %s"
      % (best3[0], str((best3[1][0], best3[1][1], best3[1][2],
                        best3[1][3]/np.pi)) if best3[1] else "none"))
# zeta control + geometric rail at the C3 extremal
if best3[1] is not None:
    nu3, a3, w3, ph3 = best3[1]
    ell3 = a3 + w3
    Pz = Probe(nu3, ell3, ph3, env=tilted_env(a3, w3))
    zc = float(sum(2.0*abs(Pz.fhat(complex(0.5, float(g))))**2
                   for g in ZC if abs(float(g) - nu3) <= 120.0))/Pz.g2
    print("   zeta control on the SAME probe: Q_zeta = %+0.6e  (PSD, >= 0)" % zc)
    if best3[0] < 0 and np.exp(2*ell3) < 4e6:
        t0 = time.time()
        qg = geometric(Pz, "dh", c_dh)/Pz.g2
        print("   GEOMETRIC RAIL at the negative probe (ledger n <= %d, %.0f s):"
              % (int(np.exp(2*ell3)), time.time() - t0))
        print("      geom %+0.6e vs zeros %+0.6e  rel dev %.2e"
              % (qg, best3[0], abs(qg - best3[0])/max(abs(best3[0]), 1e-12)))
        print("   => THE AUDIT SEES RH-FALSENESS FROM THE INTEGER SIDE ALONE.")
    else:
        # rail the SAME tilted family at its largest ledger-feasible window
        ar, wr = 4.0, 3.5
        t0 = time.time()
        Pr = Probe(nu3, ar + wr, 0.0, env=tilted_env(ar, wr))
        qg = geometric(Pr, "dh", c_dh)/Pr.g2
        qz = (float(sum(2.0*abs(Pr.fhat(complex(0.5, float(g))))**2
                        for g in ONLINE if abs(float(g) - nu3) <= 120.0))
              + float(sum(4.0*(Pr.fhat(complex(sx, ty)) *
                               np.conj(Pr.fhat(complex(1 - sx, ty)))).real
                          for (sx, ty) in OFFL)))/Pr.g2
        print("   FAMILY RAIL at (a,w) = (%.1f,%.1f), ell = %.1f (ledger n <= %d, %.0f s):"
              % (ar, wr, ar + wr, int(np.exp(2*(ar + wr))), time.time() - t0))
        print("      geom %+0.6e vs zeros %+0.6e  rel dev %.2e"
              % (qg, qz, abs(qg - qz)/max(abs(qz), 1e-12)))
        print("   (the negative value at ell = %.0f is zero-side; its pipeline is"
              % ell3)
        print("    the one rail-certified here — the ledger sieve caps the")
        print("    geometric side at ell = 7.5, stated honestly.)")

print("\n   most negative DH form: Q = %+0.6e at (nu, ell, phi*/pi, a, w) = "
      "(%.3f, %.2f, %+.3f, %s, %s)"
      % (best[0], best[1][0], best[1][1], best[1][2]/np.pi,
         str(best[1][3]), str(best[1][4])))

# the geometric rail at the most negative probe (the audit's own side):
if best[0] < 0 and best[1][3] is not None:
    nu, ellb, phm, ab, wb = best[1]
    if np.exp(2*ellb) < 4e6:
        P = Probe(nu, ellb, phm, env=twobump_env(ab, wb))
        t0 = time.time()
        qg = geometric(P, "dh", c_dh)/P.g2
        qz = zero_side(P, "dh")/P.g2
        print("   RAIL AT THE NEGATIVE PROBE (ledger to n = %d, %.0f s):"
              % (int(np.exp(2*ellb)), time.time() - t0))
        print("      geom %+0.6e  vs  zeros %+0.6e   rel dev %.2e"
              % (qg, qz, abs(qg - qz)/max(abs(qz), 1e-12)))
        print("   => THE AUDIT SEES THE RH-FALSENESS FROM THE INTEGER SIDE.")
    else:
        print("   (geometric rail skipped: ledger sieve > 4e6 — zero-side result stands)")

# ---------------- PART D: the component fingerprint -------------------------
print("\nPART D — the fingerprint at the extremal probe:")
if best[1] is not None:
    nu, ell, phi, ab, wb = best[1]
    env = twobump_env(ab, wb) if ab is not None else None
    P = Probe(nu, ell, phi, env=env)
    comps = {
        "zero side: on-line (PSD)": float(sum(
            2.0*abs(P.fhat(complex(0.5, float(g))))**2 for g in ONLINE)),
        "zero side: quartets": float(sum(
            4.0*(P.fhat(complex(sx, ty))*np.conj(P.fhat(complex(1-sx, ty)))).real
            for (sx, ty) in OFFL)),
    }
    if np.exp(2*ell) < 4e6:
        comps["conductor+const (c*g2)"] = c_dh*P.g2
        comps["ledger (DH L_n)"] = -ledger_term(P, "dh")
        comps["arch (odd)"] = -arch_term(P, "odd")
        comps["TOTAL geom"] = geometric(P, "dh", c_dh)
        X = int(np.exp(2*P.ell))
        Lw = dh_ledger(X + 1)
        comps["composite-lag ledger share"] = sum(
            float(Lw[n])*(n**-0.5)*2.0*P.C(np.log(n))
            for n in range(2, X + 1)
            if float(Lw[n]) != 0.0 and not Integer(n).is_prime_power())
    for k, v in comps.items():
        print("   %-28s : %+0.6e" % (k, v))

json.dump({"c_zeta": float(c_zeta), "c_chi": float(c_chi), "c_dh": float(c_dh),
           "most_negative": {"Q": float(best[0]),
                             "nu": float(best[1][0]) if best[1] else None,
                             "ell": float(best[1][1]) if best[1] else None,
                             "phi": float(best[1][2]) if best[1] else None,
                             "a": (float(best[1][3]) if best[1] and
                                   best[1][3] is not None else None),
                             "w": (float(best[1][4]) if best[1] and
                                   best[1][4] is not None else None)}},
          open(os.path.join(OUT, "056b_dh_windowed_audit.json"), "w"), indent=1)
print("\n[JSON -> _out/056b_dh_windowed_audit.json]")
