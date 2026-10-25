#!/usr/bin/env sage
# =============================================================================
# 092 (the board's #3): THE STANDING DETECTOR SWEEP — 056b's calibrated
# off-line-zero detector (the C3 tilted family: it FOUND the documented
# DH quartet with the zeta-control positive on the identical probe)
# swept on zeta across the cached-zero range, THE GEOMETRIC WAY (the
# zero-side is tautologically PSD on an on-line spectrum; the detector
# must read the ARITHMETIC).
# DESIGN: Part 0 calibration (c_zeta refit at the 056b probe — must
#   match the saved 3.108241); Part 1 the DH POSITIVE CONTROL (zero-
#   side, the planted quartet): find the minimal tilted config that
#   detects; Part 2 THE SWEEP: at the detecting config, min-over-phase
#   geometric Q_zeta at the nu-ladder (the 036 guard: the FULL ladder,
#   no early stop), with the identity rail (geom vs zero-side closure)
#   at three stations per config. OUTPUT: the "validated-detector
#   silent" ledger. HONESTY (032): verified heights = consistency; the
#   value = a standing falsification instrument + the categorically
#   better sentence.
# =============================================================================
import numpy as np
import json, os, functools, time
print = functools.partial(print, flush=True)

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(16)
EULER_GAMMA = float(np.euler_gamma)

ZC = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
DH = json.load(open(os.path.join(OUT, "dh_zeros_cache.json")))
BETA = DH["beta"]
ONLINE = list(DH["online_zeros_t"])
EXTD = json.load(open(os.path.join(OUT, "dh_zeros_ext200.json")))
ONLINE = sorted(set([float(z) for z in ONLINE] + [float(z) for z in EXTD["online"]]))
# the documented off-line quartet ordinates (sigma, t):
SIG_OFF = float(DH.get("offline_sigma", 0.808517182))
T_OFF = DH.get("offline_t", [85.699348, 114.163343])
OFFL = [(SIG_OFF, float(t)) for t in T_OFF]

print("="*74)
print("092: THE STANDING DETECTOR SWEEP (geometric, DH-calibrated)")
print("="*74)
print("   DH cache: %d online zeros; quartet sigma = %.6f at t = %s"
      % (len(ONLINE), SIG_OFF, T_OFF))

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)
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

class Probe:
    def __init__(self, nu, ell, phi=0.0, NG=12001, env=None):
        self.nu, self.ell, self.phi = float(nu), float(ell), float(phi)
        self.env = env if env is not None else (lambda yy: bump(yy/self.ell))
        y = np.linspace(-self.ell, self.ell, NG)
        self.y = y; self.dy = y[1]-y[0]
        self.fv = self.env(y)*np.cos(self.nu*y + self.phi)
        self.gv = self.fv*np.exp(0.5*y)
        w = np.full(NG, self.dy); w[0] = w[-1] = self.dy/2
        self.w = w
        self.g2 = float(np.sum(w*self.gv*self.gv))
        NF = 1 << int(np.ceil(np.log2(2*NG)))
        FT = np.fft.rfft(self.gv, NF)
        ac = np.fft.irfft(np.abs(FT)**2, NF)*self.dy
        self.aclag = np.arange(NG)*self.dy
        self.acv = ac[:NG]
    def Cvec(self, xs):
        return np.interp(np.abs(xs), self.aclag, self.acv, right=0.0)
    def fhat(self, s):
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

def arch_term(P):
    NPAN = max(60, int(np.ceil(2*P.ell/0.02)))
    e = np.linspace(0.0, 2*P.ell, NPAN+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    xn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wn = (h[:, None]*GLW[None, :]).ravel()
    Cv = P.Cvec(xn)
    den = 1.0 - np.exp(-2*xn)
    val = float(np.sum(wn*(np.exp(-xn/2)*2*Cv - 2*np.exp(-xn)*P.g2)/den))
    val += -2.0*float(np.arctanh(np.exp(-2*P.ell)))*P.g2
    return val

_VM = {}
def vm_arrays(X):
    X = int(X)
    if X not in _VM:
        ns, ws = [], []
        for p in prime_range(2, X+1):
            lp = float(np.log(p)); n = p
            while n <= X:
                ns.append(float(np.log(n))); ws.append(lp*float(n)**-0.5); n *= p
        _VM[X] = (np.array(ns), np.array(ws))
    return _VM[X]

def ledger_zeta(P):
    X = int(np.exp(2*P.ell)*(1-1e-12))
    ns, ws = vm_arrays(X)
    return float(np.sum(ws*2.0*P.Cvec(ns)))

def zero_side(P, kind):
    zs = ZC if kind == "zeta" else np.array(ONLINE)
    tot = 0.0
    for g in zs:
        g = float(g)
        if P.nu > 60.0 and abs(g - P.nu) > 120.0: continue
        v = P.fhat(complex(0.5, g))
        tot += 2.0*(v.real*v.real + v.imag*v.imag)
    if kind == "dh":
        for (sx, ty) in OFFL:
            vp = P.fhat(complex(sx, ty)); vm = P.fhat(complex(1.0-sx, ty))
            tot += 4.0*(vp*np.conj(vm)).real
    return tot

def geom_zeta(P, c):
    bnd = 2.0*P.fhat(0.0).real*P.fhat(1.0).real
    return bnd - ledger_zeta(P) - (c*P.g2 + arch_term(P))

# ---------------- Part 0: calibration rail -------------------------------------
print("\n[Part 0] c_zeta refit at the 056b calibration probe (bump, nu=15,"
      " ell=0.52):")
calib = Probe(15.0, 0.52)
c_zeta = (geom_zeta(calib, 0.0) - zero_side(calib, "zeta"))/calib.g2
print("   c_zeta = %.6f   [056b saved: 3.108241 — rail %s]"
      % (c_zeta, "OK" if abs(c_zeta - 3.108241) < 2e-3 else "FAIL"))

# ---------------- the DH arithmetic side (divisor-sieve ledger, odd arch) ----
CHI = {0: 0.0, 1: 1.0, 2: -1.0, 3: -1.0, 4: 1.0}
ACOEF = {1: 1.0, 2: float(BETA), 3: -float(BETA), 4: -1.0, 0: 0.0}
def dh_ledger_sieve(N):
    L = np.array([ACOEF[n % 5] for n in range(N + 1)])*np.log(
        np.maximum(np.arange(N + 1), 1))
    L[0] = 0.0; L[1] = 0.0
    for d in range(2, N + 1):
        for m in range(2*d, N + 1, d):
            L[m] -= L[d]*ACOEF[(m // d) % 5]
    return L
def arch_odd(P):
    NPAN = max(60, int(np.ceil(2*P.ell/0.02)))
    e = np.linspace(0.0, 2*P.ell, NPAN+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    xn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wn = (h[:, None]*GLW[None, :]).ravel()
    Cv = P.Cvec(xn)
    den = 1.0 - np.exp(-2*xn)
    val = float(np.sum(wn*(np.exp(-3*xn/2)*2*Cv - 2*np.exp(-xn)*P.g2)/den))
    val += -2.0*float(np.arctanh(np.exp(-2*P.ell)))*P.g2
    return val
ELL_D = 4.0
_LDH = dh_ledger_sieve(int(np.exp(2*ELL_D)) + 1)
def ledger_dh(P):
    X = int(np.exp(2*P.ell)*(1-1e-12))
    ns = np.arange(2, X+1)
    w = _LDH[2:X+1]
    nz = w != 0.0
    return float(np.sum(w[nz]*(ns[nz]**-0.5)*2.0*P.Cvec(np.log(ns[nz]))))
def geom_dh(P, c):
    return -ledger_dh(P) - (c*P.g2 + arch_odd(P))
def zs_dh_online(P):
    tot = 0.0
    for g in ONLINE:
        g = float(g)
        if P.nu > 60.0 and abs(g - P.nu) > 120.0: continue
        v = P.fhat(complex(0.5, g))
        tot += 2.0*(v.real*v.real + v.imag*v.imag)
    return tot
def quartet_term(P):
    tot = 0.0
    for (sx, ty) in OFFL:
        vp = P.fhat(complex(sx, ty)); vm = P.fhat(complex(1.0-sx, ty))
        tot += 4.0*(vp*np.conj(vm)).real
    return tot

# ---------------- Part 1 (v2): THE MISCLOSURE DETECTOR, DH-validated -----------
# [v1 lesson, recorded: the tilted zero-side detector needs ell >= 12
# (the C3 windows) where the geometric side is infeasible (vM to e^24);
# the MISCLOSURE instrument [geom - on-line zero side] IS the quartet
# term when off-line content exists -- sign-free, big at plain-bump
# small windows, and arithmetic-readable. Validation: the misclosure
# must TRACK the directly computed quartet term at the documented
# ordinates, and sit at rail grade away from them.]
print("\n[Part 1 v2] THE MISCLOSURE DETECTOR (ell = %.1f bumps): fit c_dh"
      " at nu=15; misclosure vs the direct quartet term:" % ELL_D)
Pc = Probe(15.0, ELL_D)
c_dh = (geom_dh(Pc, 0.0) - (zs_dh_online(Pc) + quartet_term(Pc)))/Pc.g2
print("   c_dh = %.6f (fitted once, disclosed; quartet included at the"
      " calibration probe)" % c_dh)
print("   nu      | misclosure/g2   quartet/g2    [detection = they TRACK;"
      " rail elsewhere]")
DET = {}
for nu in (15.0, 40.0, 60.0, 75.0, 85.699348, 95.0, 105.0, 114.163343, 130.0):
    P = Probe(nu, ELL_D)
    mis = (geom_dh(P, c_dh) - zs_dh_online(P))/P.g2
    qt = quartet_term(P)/P.g2
    DET[nu] = (float(mis), float(qt))
    print("   %7.3f | %+0.5e   %+0.5e   ratio %s"
          % (nu, mis, qt, "%.4f" % (mis/qt) if abs(qt) > 1e-12 else "--"))
hit = [nu for nu in (85.699348, 114.163343)
       if abs(DET[nu][1]) > 5e-3 and abs(DET[nu][0]/DET[nu][1] - 1) < 0.25]
print("   DH VALIDATION: quartet tracked at %d/2 documented ordinates"
      % len(hit))

# ---------------- Part 2 (v2): the zeta misclosure + positivity sweep ----------
print("\n[Part 2 v2] the zeta sweep (misclosure = the off-line signal;"
      " min-phase geometric Q = the positivity; 036 full ladder):")
NUS = [15.0, 40.0, 80.0, 120.0, 170.0, 230.0, 300.0, 380.0, 460.0, 550.0, 640.0]
Pz = Probe(15.0, ELL_D)
c_z4 = (geom_zeta(Pz, 0.0) - zero_side(Pz, "zeta"))/Pz.g2
print("   c_zeta(ell=4) = %.6f (fitted once; disclosed)" % c_z4)
print("   nu      | misclosure/g2  [|.| <= rail = NO off-line signal] |"
      " Qmin_geom (>=0)")
LED = {}
for nu in NUS:
    P = Probe(nu, ELL_D)
    mis = (geom_zeta(P, c_z4) - zero_side(P, "zeta"))/P.g2
    vals = {}
    for phi in (0.0, 0.25*np.pi, 0.5*np.pi):
        Pp = Probe(nu, ELL_D, phi)
        vals[phi] = geom_zeta(Pp, c_z4)/Pp.g2
    c0 = 0.5*(vals[0.0] + vals[0.5*np.pi]); c1 = 0.5*(vals[0.0] - vals[0.5*np.pi])
    c2 = vals[0.25*np.pi] - c0
    qmin = c0 - np.hypot(c1, c2)
    LED[nu] = dict(mis=float(mis), qmin=float(qmin))
    print("   %6.1f | %+0.4e                                  | %+0.4e  %s"
          % (nu, mis, qmin,
             "SILENT" if (abs(mis) < 2e-2 and qmin > -1e-6) else "<<< CHECK"))
json.dump(dict(c_zeta_052=c_zeta, c_dh=c_dh, c_zeta_ell4=c_z4,
               dh_validation={str(k): v for k, v in DET.items()},
               ledger={str(k): v for k, v in LED.items()}),
          open(os.path.join(OUT, "092_standing_detector.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/092_standing_detector.json]")
