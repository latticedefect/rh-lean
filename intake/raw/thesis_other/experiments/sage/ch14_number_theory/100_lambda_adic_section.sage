#!/usr/bin/env sage
# =============================================================================
# 100: THE LAMBDA-ADIC SECTION, FIRST BUILD — the compression family over the
# decompression axis constructed AS ONE OBJECT, its exact anatomy derived
# (germ + Stokes towers), and THE STOKES DATA MEASURED: the section's
# obstruction terms are sign-definite.
#
# THE OBJECT. On the windowed class (modes f_i, dressed Mg = f e^{y/2}),
# the arch family MA_q = (log 4pi + gamma) G + SUM_{k>=1} h g(kh), h = log q,
# with g(x) = [e^{-x/2} c_s(x) - e^{-x} c_s(0)]/(1 - e^{-2x}) (the 073
# subtracted integrand; c_s = symmetrized dressed correlation). The SECTION
# is Q(h) := A - [MA_q - MA] viewed as ONE function of h. EXACT ANATOMY
# (half-line Poisson, derived in-header):
#   SUM_{k>=1} h g(kh) - INT_0^inf g = -(h/2) g(0) + SUM_{m>=1} T_m(h),
#   T_m(h) = ghat_e(2 pi m / h),  ghat_e(nu) = 2 INT_0^inf g(x) cos(nu x) dx.
# So:  Q(h) = Q(0) + (h/2) g(0) - SUM_m T_m(h)  entrywise-exactly.
#   * the GERM: (h/2) g(0) = (h/4) c_s(0)/... with g(0) = c_s(0)/4 measured
#     in-run (no borrowed constants — the convention-bug insurance);
#   * the STOKES TOWERS T_m: the q-world's own zero towers aliased through
#     the class (074's identity, now isolated ENTRYWISE as matrices).
# THE KINK CALCULUS (derived): the even extension of g has a derivative kink
# at 0 (g'(0) != 0), so T_m ~ -2 g'(0)/nu_m^2 = (h^2/2pi^2m^2)(H/2 - G/8)
# + (in-band spectral lobe when nu_m is inside the class reach). 073 proved
# K2' = H/2 - G/8 is PSD — HENCE THE REGISTERED PREDICTIONS:
#   P-1 (rail): the Poisson identity closes entrywise at the grid floor.
#   P-2 (THE STOKES SIGN): T_m is PSD-dominated: out-of-band (nu_m beyond
#       the class reach) T_m ~ PSD kink matrix prop to K2'; in-band, T_m
#       carries the rank-2 tower-Gram lobe (also definite). Measured:
#       eigenvalue spectra at (q, m) on both sides of the crossover.
#   P-3 (shape): out-of-band T_m/(h^2/2pi^2m^2) -> K2' entrywise; in-band
#       overlap with the rank-2 W(nu) = Re[V V*] tower-Gram.
#   P-4 (the escape): at fixed m, nu_m = 2pi m/h -> inf as h -> 0 and
#       T_m -> 0 like h^2 — the towers escape, leaving the germ: the
#       section's h -> 0 limit is controlled by germ + summable PSD data.
# KILL: indefinite T_m with O(1) negative mass in BOTH regimes — the
# simple PSD-Stokes form of Conjecture Lambda dies (recorded either way).
# =============================================================================
import numpy as np, json, os, functools
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("100: THE LAMBDA-ADIC SECTION — built; the Stokes data measured")
print("="*74)

KTRIG = 8
lam2 = 6.5; ell = float(np.log(np.sqrt(lam2)))
NM = 2*KTRIG + 1
NY = 16384
y = np.linspace(-ell, ell, NY, endpoint=False); dy = y[1] - y[0]

def modes_on(yv):
    t = yv/ell
    bu = np.where(np.abs(t) < 1.0,
                  np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*yv/ell))
        out.append(bu*np.sin(k*np.pi*yv/ell))
    return np.array(out)

Mo = modes_on(y)*np.exp(0.5*y)        # dressed modes Mg_i on the grid
G = (Mo @ Mo.T)*dy                    # dressed Gram
dMo = np.gradient(Mo, dy, axis=1)
H = (dMo @ dMo.T)*dy                  # H^1 Gram
K2p = H/2 - G/8
print("[class] %d modes, lam^2 = %.1f, ell = %.4f; class reach ~ %.1f"
      % (NM, lam2, ell, KTRIG*np.pi/ell))
print("        K2' = H/2 - G/8: min eig %.4e (073's PSD clause: %s)"
      % (float(np.linalg.eigvalsh(K2p)[0]),
         "PSD" if np.linalg.eigvalsh(K2p)[0] > -1e-9 else "NOT PSD"))

# [100b PATCH, task #4: the small-x floor — the first build's single-point
# g(0) patch left an 8e-2 rail and fed noise to all three consumers (lattice
# sum, integral, towers). Replaced by the DERIVED series on x < XSER:
# g(x) = c_s(0)/4 - K2'*x + O(x^2) (Theorem 19.1's constants g(0) = G/2,
# g'(0) = G/8 - H/2 = -K2'). Outputs refreshed in place.]
XSER = 0.05
# correlations c_s_ij(x) on x-grid via FFT (zero-padded), x in [0, 2*ell)
NP2 = 2*NY
F = np.fft.rfft(Mo, NP2, axis=1)
NX = NY                                # x = j*dy, j = 0..NY-1 covers [0,2ell)
xs = np.arange(NX)*dy
CS = np.zeros((NM, NM, NX))
for i in range(NM):
    Ci = np.fft.irfft(np.conj(F[i:i+1, :])*F, NP2, axis=1)[:, :NX]*dy
    CS[i, :, :] = Ci                  # C_ij(x) = INT Mg_i(y) Mg_j(y+x) dy
CS = CS + np.transpose(CS, (1, 0, 2))  # symmetrized c_s
cs0 = CS[:, :, 0].copy()
# g(x) entrywise on the grid (finite limit at 0 by the subtraction)
with np.errstate(divide='ignore', invalid='ignore'):
    num = np.exp(-xs/2)[None, None, :]*CS - np.exp(-xs)[None, None, :]*cs0[:, :, None]
    den = -np.expm1(-2*xs)
    gx = num/den[None, None, :]
g0 = cs0/4 - 0*cs0
# [100b CORRECTED BY ITS OWN RUN — the 19th instrument lesson]: the linear
# series patch at XSER = 0.05 failed its crossover (2.2 rel) because g's
# curvature is H-scale: the series radius |g(0)|/||K2'|| ~ 0.002 < dx. The
# first build's 8e-2 "rail" was REAL CURVATURE, not noise — the small-x
# handling was never the floor. Reverted to the exact single point; the
# true floor was the TOWER-SUM TRUNCATION (fixed below with the analytic
# kink tail).
gx[:, :, 0] = cs0/4                    # g(0) = c_s(0)/4 exact (L'Hopital)

# analytic tail x > Xc = 2ell - dy: g = -cs0 e^{-x}/(1-e^{-2x}) = -cs0 SUM e^{-(2j+1)x}
Xc = xs[-1] + dy
def tail_int(a):    # INT_Xc^inf e^{-(2j+1)x} e^{i a x} dx summed, times -cs0
    s = 0
    for j in range(40):
        c = 2*j + 1
        s += np.exp(-(c - 1j*a)*Xc)/(c - 1j*a)
    return s

def MA_lattice(h):                     # SUM_{k>=1} h g(kh), tail analytic
    ks = np.arange(1, int(Xc/h)+1)
    xk = ks*h
    idx = np.minimum((xk/dy).astype(int), NX-1)
    fr = xk/dy - idx
    gv = gx[:, :, idx]*(1-fr) + gx[:, :, np.minimum(idx+1, NX-1)]*fr
    S = h*np.sum(gv, axis=2)
    # lattice tail beyond Xc: geometric sums exact
    k0 = ks[-1] + 1
    Tl = 0
    for j in range(40):
        c = 2*j + 1
        r = np.exp(-c*h)
        Tl += r**k0/(1 - r)
    return S - cs0*h*Tl

I_g = np.trapz(gx, dx=dy, axis=2) + (-cs0)*np.real(tail_int(0.0))
def T_stokes(nu):                      # ghat_e(nu) = 2 INT_0^inf g cos(nu x)
    co = np.cos(nu*xs)
    main = 2*np.trapz(gx*co[None, None, :], dx=dy, axis=2)
    return main + 2*(-cs0)*np.real(tail_int(nu))

print("\n[P-1] the Poisson rail: lattice - integral vs -(h/2)g(0) + SUM T_m")
print("      [100b: + the ANALYTIC kink tail for m > M — the true floor:")
print("       SUM_{m>M} T_m ~ (h^2/2pi^2) K2' psi'(M+1)]:")
from scipy.special import polygamma
MTOW = 60
tail_kink = float(polygamma(1, MTOW+1))
for q in [1.5, 1.2, 1.1, 1.05]:
    h = float(np.log(q))
    lhs = MA_lattice(h) - I_g
    Msum = sum(T_stokes(2*np.pi*m/h) for m in range(1, MTOW+1))
    rhs = -(h/2)*(cs0/4) + Msum + (h*h/(2*np.pi**2))*tail_kink*K2p
    dev = float(np.max(np.abs(lhs - rhs)))/float(np.max(np.abs(lhs)))
    print("   q = %.2f (h = %.4f): entrywise rel dev = %.2e" % (q, h, dev))

print("\n[P-2/P-3] THE STOKES DATA: spectra of T_m and the kink/K2' shape:")
print("   (class reach ~ %.1f; nu_m = 2 pi m / h)" % (KTRIG*np.pi/ell))
print("   q      m   nu_m    min-eig      max-eig     neg-frac   K2'-corr")
res = {}
for q in [1.5, 1.2, 1.1, 1.05]:
    h = float(np.log(q))
    for m in [1, 2, 3]:
        nu = 2*np.pi*m/h
        T = T_stokes(nu)
        T = (T + T.T)/2
        ev = np.linalg.eigvalsh(T)
        negfrac = float(np.sum(np.abs(ev[ev < 0]))/np.sum(np.abs(ev)))
        kink = (h*h/(2*np.pi**2*m*m))*K2p
        corr = float(np.sum(T*kink)/np.sqrt(np.sum(T*T)*np.sum(kink*kink)))
        res["q%.2f_m%d" % (q, m)] = dict(nu=nu, min=float(ev[0]),
                                         max=float(ev[-1]), negfrac=negfrac,
                                         K2corr=corr)
        print("   %.2f   %d  %6.1f   %+.3e   %+.3e   %.4f     %+.3f"
              % (q, m, nu, ev[0], ev[-1], negfrac, corr))

print("\n[P-4] the escape at fixed m = 1: ||T_1(h)||/h^2 (should -> |K2'|/2pi^2):")
tgt = float(np.linalg.norm(K2p)/(2*np.pi**2))
for q in [1.2, 1.1, 1.05, 1.02, 1.01]:
    h = float(np.log(q))
    T = T_stokes(2*np.pi/h)
    print("   q = %.2f : ||T_1||/h^2 = %.4f   (kink target %.4f)"
          % (q, float(np.linalg.norm(T))/h**2, tgt))

json.dump(res, open(os.path.join(OUT, "100_lambda_adic.json"), "w"), indent=1)
print("\n[JSON -> _out/100_lambda_adic.json]")
