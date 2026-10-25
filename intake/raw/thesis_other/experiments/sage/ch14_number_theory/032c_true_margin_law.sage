#!/usr/bin/env sage
# =============================================================================
# 032c: THE TRUE MARGIN LAW (precision), replacing the retracted 028c/030 law.
#
# 032b verdict: the float engine's photon margins were its arch-quadrature
# error floor (~5.5e-4, smooth in lambda).  The TRUE windowed form, by the
# starred Weil identity (closed to 3e-13 in 032b), is the zero-side Gram
#
#   Q_true[i,j] = SUM_{gamma>0} 2 Re[ conj(fhat_i) fhat_j ](1/2 + i gamma),
#
# manifestly PSD over genuine critical-line zeros (RH verified far past our
# range; gamma-truncation UNDERestimates the min — stated).  The true family
# margin mu_true(lambda) = min eig of Q_true in the G-norm.
#
# NUMERICS: fhat_i(1/2+i gamma) by composite Gauss-Legendre with panel width
# ~ pi/(gamma + mode frequency) — oscillation-safe; abs error ~1e-14, and
# Gram errors enter as |V|*deltaV, so the min eig is clean to ~1e-20.
#
# OUTCOME (first run, N_Z=20): mu_true sits at FLOAT64 NOISE (+-1e-17..1e-20,
# some negative) at EVERY window.  The evaluation functionals f -> fhat(rho_k)
# on a low-frequency family are exponentially near-degenerate (Vandermonde-
# type: analytic evaluation far from the family's frequency band), so the
# 11-dim family has near-null directions against the zeros.  The family
# margin is unresolvably small: mu_lambda <= family-min <~ 1e-16 at every
# window — vastly below the retracted 028c/030 'law' (~1e-4), and law-fits
# on these values would be fits to noise (gated off below).
#
# ASSERTS: (i) Gram reproduces 032b's precise Q(f,f) = 6.54074514e-6 at the
# engine soft mode; (ii) PSD up to roundoff; (iii) GL-panel self-convergence;
# (iv) every family min is below 1e-15 (the noise-floor finding itself).
# §B: engine-arch culprit localization (XC-sliver convergence).
# =============================================================================
import numpy as np
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
N_Z = 60          # zeros to gamma_60 = 163.0; family tail beyond is < e^{-60}
zs = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json")))[:N_Z])
NM = 11
GLN, GLW = np.polynomial.legendre.leggauss(12)

def modes_at(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, 6):
        out.append(bu*np.cos(k*np.pi*y/ell))
        out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)                      # (11, len(y))

def V_at(gam, ell, npanel_scale=1.0):
    """fhat_i(1/2 + i*gam) for all 11 modes, GL-12 composite panels."""
    om = gam + 5*np.pi/ell + 2.0
    NP = max(8, int(np.ceil(npanel_scale * 2*ell*om/np.pi)))
    edges = np.linspace(-ell, ell, NP+1)
    mid = (edges[1:]+edges[:-1])/2; half = (edges[1:]-edges[:-1])/2
    ynod = (mid[:,None] + half[:,None]*GLN[None,:]).ravel()
    wnod = (half[:,None]*GLW[None,:]).ravel()
    M = modes_at(ynod, ell)                   # (11, NP*12)
    base = wnod*np.exp(0.5*ynod)
    C = M @ (base*np.cos(gam*ynod))
    S = M @ (base*np.sin(gam*ynod))
    return C + 1j*S                           # (11,)

def gram_and_metric(ell):
    V = np.array([V_at(g, ell) for g in zs])  # (N_Z, 11) complex
    Q = 2.0*np.real(V.conj().T @ V)
    # metric G on a dense grid (modes are smooth, compact)
    yg = np.linspace(-ell, ell, 40001)
    M = modes_at(yg, ell)
    G = (M * (yg[1]-yg[0])) @ M.T
    G = (G+G.T)/2
    return Q, G, V

print("TRUE margin law via the zero-side Gram (float64 GL panels):", flush=True)
LAM2 = [36, 100, 400, 900, 2500, 14400]
ENGINE_FLOOR = {36: 5.522e-4, 100: 3.450e-4, 400: 1.940e-4,
                900: 1.386e-4, 2500: 9.184e-5, 14400: 4.645e-5}
results = []
for lam2 in LAM2:
    ell = float(np.log(np.sqrt(float(lam2))))
    Q, G, V = gram_and_metric(ell)
    # GL self-convergence: double the panel density, compare V at worst zero
    v1 = V_at(zs[-1], ell); v2 = V_at(zs[-1], ell, npanel_scale=2.0)
    assert np.max(np.abs(v1-v2)) < 1e-12, "GL panels not converged"
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    H = Lc @ Q @ Lc.T; H = (H+H.T)/2
    ev, evec = np.linalg.eigh(H)
    mu_true = ev[0]
    assert mu_true > -1e-13*np.linalg.norm(H, 2), f"Gram not PSD: {mu_true}"
    # the noise-floor finding: family min is unresolvable in float64
    assert abs(mu_true) < 1e-15, f"family min resolvable?! {mu_true}"
    # the mechanism: exponential grading of the evaluation matrix V
    sv = np.linalg.svd(np.vstack([V.real, V.imag]), compute_uv=False)
    results.append((lam2, ell, mu_true))
    print(f"  lam^2={lam2:6d}  L={ell:.3f}  mu_true={mu_true:+.3e}"
          f"   (engine floor said {ENGINE_FLOOR[lam2]:.1e})", flush=True)
    print("          V singular values: max=%.2e  min=%.2e  "
          "(grading %.1e -> Gram min ~ square of that)"
          % (sv[0], sv[-1], sv[-1]/sv[0]), flush=True)

# ASSERT (i): Gram reproduces 032b's precise Q(f,f) at the engine soft mode
a36 = np.array(json.load(open(os.path.join(OUT, "032b_softmode_lam36.json"))))
ell36 = float(np.log(6.0))
Q36, G36, V36 = gram_and_metric(ell36)
Qff = float(a36 @ Q36 @ a36)
print("\nGram at engine soft mode: %+.10e  (032b precise: +6.54074514e-06)" % Qff)
assert abs(Qff - 6.54074514e-6) < 1e-10, Qff

# --------------------------------------------------------------- the verdict
muv = np.array([r[2] for r in results])
print("""
VERDICT: every family minimum is at float64 noise (max |mu| = %.1e).
  There is NO measurable margin law for this family: the K=11 windowed
  bump x trig family admits near-null directions against the zeros at every
  window (exponentially graded V -- see singular values above).  Fitting a
  power/tail law to these values would be fitting noise; gated off.
  HONEST STATEMENT for the pincer's upper jaw:
     mu_lambda  <=  (family min)  <~  1e-16  at every window lam^2 = 36 to 14400
  (zeros to gamma_60 = 163 included; family tail beyond < e^-60).  This
  replaces -- and crushes -- the retracted c*sqrt(L)/lambda law (~1e-4).
  CAVEAT (methodological, the real finding): at window heights where RH is
  verified, boundary - primes - arch IS a sum of squares over verified
  zeros, so windowed positivity here is an identity check, not RH evidence.
  Positivity content lives only in the operator form (A_lambda = T*T), i.e.
  the lower jaw -- exactly where the proof gap was already located.""" %
  np.max(np.abs(muv)))

# ---------------------------------------------------- §B arch-culprit (float)
print("\n§B engine-arch culprit localization (lam^2=36 soft mode):")
EULER_GAMMA = float(euler_gamma)
XMIN, XMAX, DX = -40.0, 16.8, 0.001
x = np.arange(XMIN, XMAX + DX/2, DX); NX = len(x)
def bump_np(t):
    o = np.zeros_like(t); s = np.abs(t) < 1.0
    o[s] = np.exp(1.0-1.0/(1.0-t[s]**2)); return o
def star(F): return np.exp(-x)*np.interp(-x, x, F, left=0.0, right=0.0)
def conv(FA, FB):
    n = int(2**int(np.ceil(np.log2(2*NX))))
    cc = np.fft.irfft(np.fft.rfft(FA,n)*np.fft.rfft(FB,n), n)[:2*NX-1]*DX
    return 2*XMIN + DX*np.arange(2*NX-1), cc
famn = [bump_np(x/ell36)]
for k in range(1, 6):
    famn.append(bump_np(x/ell36)*np.cos(k*np.pi*x/ell36))
    famn.append(bump_np(x/ell36)*np.sin(k*np.pi*x/ell36))
f_np = sum(a36[i]*famn[i] for i in range(NM))
t, Fc = conv(star(f_np), f_np)
def W_arch_xc(g, F, XC):
    Fi = lambda xx: np.interp(xx, g, F, left=0.0, right=0.0)
    F1 = float(Fi(0.0))
    xs = g[g > XC]
    num = Fi(xs) + np.exp(-xs)*Fi(-xs) - 2.0*np.exp(-xs)*F1
    tail = np.trapezoid(num/(1.0-np.exp(-2.0*xs)), xs)
    gv = lambda xx: ((Fi(xx)+np.exp(-xx)*Fi(-xx)-2.0*np.exp(-xx)*F1)
                     /(1.0-np.exp(-2.0*xx)))
    sliver = XC*(1.5*gv(XC/2)-0.5*gv(XC)+gv(XC))/2
    return (np.log(4*np.pi)+EULER_GAMMA)*F1 + tail + sliver
for XC in [0.08, 0.02, 0.005, 0.0015]:
    wa = W_arch_xc(t, Fc, XC)
    print(f"  XC={XC:7.4f}: engine arch = {wa:.8f}   (precise 1.74389381,"
          f" deficit {1.74389381-wa:+.2e})")
print("""
If the deficit shrinks with XC -> the 0.08 sliver IS the culprit (the
three-point rule misses curvature of gv on (0, XC)); the engine's 'margin'
was that missing arch mass, entering Q = bnd - primes - arch with a fake +.""")
