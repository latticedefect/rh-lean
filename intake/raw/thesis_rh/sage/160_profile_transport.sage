"""
160_profile_transport.sage
Numerical construction of the dimension-8 magic function g's radial profile
directly from the sphere-packing corpus's own definitions, gate checks
against the corpus's proved special values, transport to the window
coordinate w = log(u) (u = r^2), and projection onto the EVEN6 mode basis
used by 158_sigma_quadratic.sage, computing the window form W. Data only.
2026-07-03.

ROUTE (course correction from the lead, 2026-07-03): the six-segment
contour sum (I1'..I6', J1'..J6') was abandoned. Instead this uses the
corpus's OWN fast reduction to a single 1-D Laplace integral:

  gRadial(u) = (pi/2160) * sin(pi*u/2)^2 * I(u),
  I(u) = int_0^inf A(t) * exp(-pi*u*t) dt                          (u > 2)

  lean_rh_final/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IntegralA.lean
    theorem gRadial_eq_integral_A (line 31-35)

  A(t) = -t^2 * (FReal(1/t) + c*GReal(1/t)) / (Delta.resToImagAxis(1/t)).re,
  c = 18/pi^2

  lean_rh_final/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IneqCommon.lean
    abbrev c (line 32), theorem A_eq_neg_mul_FG_div_Delta (line 127-130)

FReal, GReal, Delta on the imaginary axis (z = i*t) are direct q-series,
fast-converging for t >= 1:
  F  = (E2*E4 - E6)^2                lean_rh_final/.../ModularForms/FG/Basic.lean:38
  G  = H2^3*(2H2^2+5H2*H4+5H4^2)     lean_rh_final/.../ModularForms/FG/Basic.lean:41
  Delta(it).re = e^{-2 pi t} * prod (1-e^{-2 pi n t})^24
                                      lean_rh_final/.../ModularForms/Delta/ImagAxis.lean:411-414
  E2,E4,E6 standard q-series (E2_eq / E4_q_exp / E6_q_exp in
     lean_rh_final/.../ModularForms/E2/Transform.lean:353-357,
     lean_rh_final/.../ModularForms/EisensteinBase.lean:409-410,465-466)
  H2 = Theta2^4, H4 = Theta4^4, Theta-series in
     lean_rh_final/.../ModularForms/JacobiTheta.lean:45-59

For SMALL argument s < 1 (near the real axis / slow convergence), this
script never sums the slow series directly. It uses the corpus's proved
S-transform functional equations to move to the fast argument t = 1/s > 1:
  F.resToImagAxis(1/t)  = t^12*F(it) - (12/pi)*t^11*A_E(it)*E4(it)
                            + (36/pi^2)*t^10*E4(it)^2
     lean_rh_final/.../ModularForms/FG/Inequalities.lean:321-326 (F_resToImagAxis_inv)
  H2.resToImagAxis(1/t) = t^2 * H4(it)   (line 366-368, H2_resToImagAxis_inv)
  H4.resToImagAxis(1/t) = t^2 * H2(it)   (line 371-373, H4_resToImagAxis_inv)
  G.resToImagAxis(1/t)  = t^10*H4(it)^3*(2H4(it)^2+5H4(it)H2(it)+5H2(it)^2)
     (line 376-381, G_resToImagAxis_inv)
  Delta(i/t) = t^12 * Delta(it)   (Delta_S_transform, S.z=i/t at z=it,
     lean_rh_final/.../ModularForms/Delta/Basic.lean:84)

DOMAIN NOTE (found while implementing, not assumed): the growth of A(t) as
t -> infinity is dominated by the (36/pi^2) t^10 term surviving in
F.resToImagAxis(1/t) against Delta(1/t) ~ t^12 e^{-2 pi t} in the
denominator, giving A(t) ~ C t^{-2} e^{2 pi t}. The Laplace integral I(u)
therefore converges only for u > 2 (matches exactly the "2 < u" hypothesis
of gRadial_eq_integral_A -- this is a genuine analytic constraint, not a
proof-convenience). Consequences handled explicitly below:
  * g(0) = 1 is OUT OF DOMAIN for this integral route (sin^2 factor is 0
    at u=0 and I(u) is not proved/observed convergent there). Per the
    lead's guidance this gate is reported as the corpus's CITED closed
    form (g_zero: g/Basic.lean:34, using a_zero: a/SpecialValues.lean:1042
    and b_zero: b/SpecialValues.lean:474), not computed via this integral.
  * u = 2 (r = sqrt(2)) is the boundary of the proved domain; it is probed
    from u = 2+eps as a diagnostic trend, not a strict pass/fail gate.
  * u = 4, 6, 8 (r = 2, sqrt(6), 2 sqrt(2)) are safely inside u > 2 and are
    hard zero gates (sin^2 factor is exactly 0 there and I(u) is finite).
  * The window transport (step 4) needs h_e(w) on |w| <= L/2, which for
    L = log(13) reaches down to u = e^{-L/2} = 1/sqrt(13) < 2. That
    sub-region is outside this integral's proved domain. Rather than
    reintroducing the abandoned six-segment route or guessing values, the
    transported profile is defined as h_e(w) := h(|w|) for |w| >= log(2)
    (a genuine even function, using the one available branch) and is
    smoothly tapered to exactly 0 for |w| < log(2) via a Hann bump. This
    is a disclosed scope choice, printed in the output, not a numerical
    fudge of a computed value.
"""
from sage.all import prime_powers, Integer, sigma
import mpmath as mp
import json, os, time
from numpy.polynomial.legendre import leggauss

mp.mp.dps = 25
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

PI = mp.pi
checks = {}
data = {}

# =================================================================
# 1. q-series building blocks on the imaginary axis z = i*t  (t >= 1)
# =================================================================
NTERMS = 24      # q = e^{-2 pi t} <= e^{-2 pi} ~ 1.9e-3 at worst (t=1);
                  # term ~ n^6 q^n is < 1e-60 by n=24. Ample margin at dps=25.
THETA_N = 16      # theta-series half-width; exp(-pi*1*16^2) is astronomically small.

_SIG1 = [int(sigma(n, 1)) if n > 0 else 0 for n in range(0, NTERMS + 1)]
_SIG3 = [int(sigma(n, 3)) if n > 0 else 0 for n in range(0, NTERMS + 1)]
_SIG5 = [int(sigma(n, 5)) if n > 0 else 0 for n in range(0, NTERMS + 1)]


def E2Real_direct(t):
    q = mp.e ** (-2 * PI * t)
    s = mp.mpf(0)
    qn = q
    for n in range(1, NTERMS + 1):
        s += _SIG1[n] * qn
        qn *= q
    return 1 - 24 * s


def E4Real_direct(t):
    q = mp.e ** (-2 * PI * t)
    s = mp.mpf(0)
    qn = q
    for n in range(1, NTERMS + 1):
        s += _SIG3[n] * qn
        qn *= q
    return 1 + 240 * s


def E6Real_direct(t):
    q = mp.e ** (-2 * PI * t)
    s = mp.mpf(0)
    qn = q
    for n in range(1, NTERMS + 1):
        s += _SIG5[n] * qn
        qn *= q
    return 1 - 504 * s


def Theta2Real_direct(t):
    s = mp.mpf(0)
    for n in range(-THETA_N, THETA_N + 1):
        s += mp.e ** (-PI * t * (n + mp.mpf(1) / 2) ** 2)
    return s


def Theta4Real_direct(t):
    s = mp.mpf(0)
    for n in range(-THETA_N, THETA_N + 1):
        s += (mp.mpf(-1) ** n) * mp.e ** (-PI * t * n ** 2)
    return s


def DeltaReal_direct(t):
    q = mp.e ** (-2 * PI * t)
    prod = mp.mpf(1)
    qn = q
    for n in range(1, NTERMS + 1):
        prod *= (1 - qn) ** 24
        qn *= q
    return q * prod


def AEReal_direct(t):
    return E2Real_direct(t) * E4Real_direct(t) - E6Real_direct(t)


def H2Real_direct(t):
    return Theta2Real_direct(t) ** 4


def H4Real_direct(t):
    return Theta4Real_direct(t) ** 4


c_const = 18 / PI ** 2


def FGD_safe(s):
    """Return (FReal(s), GReal(s), DeltaReal(s).re) for any s > 0, always
    routing the actual q-series summation to an argument >= 1."""
    if s >= 1:
        AE_s = AEReal_direct(s)
        F_s = AE_s ** 2
        H2_s = H2Real_direct(s)
        H4_s = H4Real_direct(s)
        G_s = H2_s ** 3 * (2 * H2_s ** 2 + 5 * H2_s * H4_s + 5 * H4_s ** 2)
        D_s = DeltaReal_direct(s)
        return F_s, G_s, D_s
    t = 1 / s  # > 1, safe
    AE_t = AEReal_direct(t)
    E4_t = E4Real_direct(t)
    F_t = AE_t ** 2
    H2_t = H2Real_direct(t)
    H4_t = H4Real_direct(t)
    D_t = DeltaReal_direct(t)
    F_s = (t ** 12) * F_t - (12 / PI) * (t ** 11) * AE_t * E4_t + (36 / PI ** 2) * (t ** 10) * E4_t ** 2
    G_s = (t ** 10) * H4_t ** 3 * (2 * H4_t ** 2 + 5 * H4_t * H2_t + 5 * H2_t ** 2)
    D_s = (t ** 12) * D_t
    return F_s, G_s, D_s


def A_kernel(t):
    s = 1 / t
    F_s, G_s, D_s = FGD_safe(s)
    return -(t ** 2) * (F_s + c_const * G_s) / D_s


def I_laplace(u):
    f = lambda t: A_kernel(t) * mp.e ** (-PI * u * t)
    return mp.quad(f, [mp.mpf('1e-8'), mp.mpf('0.1'), 1, 3, 8, 20, 50, 120, mp.inf])


def gRadial(u):
    return (PI / 2160) * mp.sin(PI * u / 2) ** 2 * I_laplace(u)


# =================================================================
# 2. GATES
# =================================================================
print("=" * 78)
print("STEP 2/3: q-series/functional-equation self-consistency + GATES")
print("=" * 78)

# Independent cross-checks (not just internal round-trips) before trusting
# any gate built on top of this pipeline:
#  (i) classical closed forms at z=i: Theta3(i)=pi^{1/4}/Gamma(3/4),
#      Delta(i)=eta(i)^24=[Gamma(1/4)/(2 pi^{3/4})]^24, E4(i)=3Gamma(1/4)^8/(2pi)^6.
#  (ii) the S-transform functional equations themselves, tested at s=0.5
#       (t=1/s=2) by comparing the functional-equation branch against a
#       DIRECT summation at s=0.5 (still fast enough, q=e^{-pi}~0.043, to
#       converge on its own -- this is a genuine test of the transcribed
#       formulas, unlike a trivial s -> 1/s -> s round-trip).
theta3_i_direct = sum([mp.e ** (-PI * mp.mpf(1) * n ** 2) for n in range(-THETA_N, THETA_N + 1)])
theta3_i_closed = PI ** mp.mpf('0.25') / mp.gamma(mp.mpf(3) / 4)
delta_i_direct = DeltaReal_direct(mp.mpf(1))
delta_i_closed = (mp.gamma(mp.mpf(1) / 4) / (2 * PI ** mp.mpf('0.75'))) ** 24
e4_i_direct = E4Real_direct(mp.mpf(1))
e4_i_closed = 3 * mp.gamma(mp.mpf(1) / 4) ** 8 / (2 * PI) ** 6
closed_form_err = max(abs(theta3_i_direct - theta3_i_closed), abs(delta_i_direct - delta_i_closed),
                       abs(e4_i_direct - e4_i_closed))
print("  classical closed-form cross-check at z=i (Theta3,Delta,E4): max|diff| = %s" % mp.nstr(closed_form_err, 6))
checks["classical: Theta3(i),Delta(i),E4(i) match closed forms"] = bool(closed_form_err < mp.mpf('1e-15'))

s_test = mp.mpf('0.5')
t_test = 1 / s_test
F_dir = AEReal_direct(s_test) ** 2
G_dir = H2Real_direct(s_test) ** 3 * (2 * H2Real_direct(s_test) ** 2 + 5 * H2Real_direct(s_test) * H4Real_direct(s_test) + 5 * H4Real_direct(s_test) ** 2)
D_dir = DeltaReal_direct(s_test)
F_fe, G_fe, D_fe = FGD_safe(s_test)
fe_err = max(abs(F_dir - F_fe), abs(G_dir - G_fe), abs(D_dir - D_fe))
print("  S-transform functional-eq vs direct series at s=0.5: max|diff| = %s" % mp.nstr(fe_err, 6))
checks["functional equations: FE branch matches direct series at s=0.5"] = bool(fe_err < mp.mpf('1e-15'))

# GATE g(0) = 1 : CITED closed form (out of domain for the u>2 integral).
a0 = -8640 * mp.mpc(0, 1) / PI          # a(0) = -8640 I / pi  [a/SpecialValues.lean:1042]
b0 = mp.mpc(0)                          # b(0) = 0             [b/SpecialValues.lean:474]
g0_cited = (PI * mp.mpc(0, 1) / 8640) * a0 - (mp.mpc(0, 1) / (240 * PI)) * b0
print("  GATE g(0)=1 [CITED closed form, g/Basic.lean:34] -> %s  (u=0 is out of the u>2 domain of the Laplace route)" % mp.nstr(g0_cited, 10))
checks["GATE g(0)=1 (cited closed form)"] = bool(abs(g0_cited - 1) < mp.mpf('1e-20'))

# GATE zeros at u = 2n, n=2,3,4 (u=4,6,8; r=2,sqrt(6),2sqrt(2)) -- safely
# inside u>2, integral finite, sin^2 factor exactly 0.
zero_gate = {}
for u_zero in [4, 6, 8]:
    val = gRadial(mp.mpf(u_zero))
    zero_gate[int(u_zero)] = float(val)
    print("  GATE zero  gRadial(u=%d) = %s" % (u_zero, mp.nstr(val, 8)))
checks["GATE zeros: gRadial(u) < 1e-6 at u in {4,6,8}"] = bool(all(abs(v) < 1e-6 for v in zero_gate.values()))
data['zero_gate'] = zero_gate

# diagnostic (not a strict gate): trend of gRadial as u -> 2+  (r -> sqrt(2)+)
trend_u2 = {}
for eps in ['0.5', '0.2', '0.05', '0.01']:
    u = 2 + mp.mpf(eps)
    val = gRadial(u)
    trend_u2[eps] = float(val)
    print("  diag  u=2+%-6s -> gRadial = %s" % (eps, mp.nstr(val, 8)))
data['trend_u_to_2plus'] = trend_u2

# GATE negativity: g(r) <= 0 for r in {1.5,1.8,2.2} i.e. u in {2.25,3.24,4.84}
neg_gate = {}
for r_samp in ['1.5', '1.8', '2.2']:
    r = mp.mpf(r_samp)
    u = r * r
    val = gRadial(u)
    neg_gate[r_samp] = {'u': float(u), 'gRadial': float(val)}
    print("  GATE r=%s (u=%s) -> gRadial = %s" % (r_samp, mp.nstr(u, 6), mp.nstr(val, 8)))
checks["GATE negativity: gRadial(u)<0 at r in {1.5,1.8,2.2}"] = bool(
    all(v['gRadial'] < 0 for v in neg_gate.values()))
data['neg_gate'] = neg_gate

print()
print("q-series/gate summary:")
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))

# =================================================================
# 3. TRANSPORT: window coordinate + EVEN6 projection + 158's blocks
# =================================================================
print()
print("=" * 78)
print("STEP 4/5: window transport, EVEN6 projection, window form W")
print("=" * 78)

LOG2 = mp.log(2)
MARGIN = mp.mpf('0.02')   # stay strictly away from the u=2 boundary


def h_func(w_pos):
    """h(w) = gRadial(e^w) * e^{w/4}, for w_pos >= log(2)+MARGIN (safe domain)."""
    u = mp.e ** w_pos
    return gRadial(u) * mp.e ** (w_pos / 4)


def hann_taper(aw, a, b):
    if aw <= a or aw >= b:
        return mp.mpf(0)
    return mp.sin(PI * (aw - a) / (b - a)) ** 2


def h_e_tapered(w, a, b):
    """Even, tapered transported profile. h_e(w) := h(|w|) for |w| in (a,b),
    0 outside -- see DOMAIN NOTE in the module docstring."""
    aw = abs(w)
    if aw <= a or aw >= b:
        return mp.mpf(0)
    return hann_taper(aw, a, b) * h_func(aw)


EVEN6 = [1, 3, 5, 7, 9, 11]
NM = len(EVEN6)
HALF = mp.mpf(1) / 2
EPS_ARCH = mp.mpf('1e-10')


def a_k_of(k, L):
    return PI * k / L


def phi_k(k, w, L):
    return mp.sqrt(2 / L) * mp.sin(a_k_of(k, L) * (w + L / 2))


# ---- 158's block machinery, copied verbatim, parametrized by X/L ----
def M01(k, c, L):
    a = a_k_of(k, L)
    return mp.sqrt(2 / L) * mp.e ** (-c * L / 2) * a * \
        (1 - (-1) ** k * mp.e ** (c * L)) / (a * a + c * c)


def corr6(i, j, t, L):
    ai, aj = a_k_of(i, L), a_k_of(j, L)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A6sym(i, j, u, L):
    return (corr6(i, j, u, L) + corr6(j, i, u, L)) / 2


def teeth_for(X, L):
    teeth = []
    for n in prime_powers(2, X + 1):
        n = int(n)
        if n >= 2 and mp.log(n) < L:
            teeth.append((n, mp.log(n), mp.log(int(Integer(n).prime_factors()[0]))))
    return teeth


def arch_entry(i, j, sigma_, L):
    A0 = A6sym(i, j, mp.mpf(0), L)
    s1, s2 = sigma_, 1 - sigma_

    def f(u):
        K = (mp.e ** (-s1 * u) + mp.e ** (-s2 * u)) / 2
        return (mp.e ** (-2 * u) * A0 - K * A6sym(i, j, u, L)) / (1 - mp.e ** (-2 * u))
    core = mp.quad(f, [EPS_ARCH, L])
    return (-mp.euler - mp.log(PI)) * A0 + 2 * (core + f(EPS_ARCH) * EPS_ARCH) \
        - A0 * mp.log(1 - mp.e ** (-2 * L))


def build_blocks(sigma_, X, L, teeth):
    legA = {k: M01(k, sigma_ - 1, L) for k in EVEN6}
    legB = {k: M01(k, sigma_, L) for k in EVEN6}
    P = mp.zeros(NM, NM)
    C = mp.zeros(NM, NM)
    A = mp.zeros(NM, NM)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            P[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in teeth:
        wgt = lam * (mp.mpf(n) ** (-sigma_) + mp.mpf(n) ** (sigma_ - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, NM):
                cc = A6sym(ki, EVEN6[J], ln, L)
                C[I, J] += wgt * cc
                if I != J:
                    C[J, I] += wgt * cc
    for I, ki in enumerate(EVEN6):
        for J in range(I, NM):
            val = arch_entry(ki, EVEN6[J], sigma_, L)
            A[I, J] += val
            if I != J:
                A[J, I] += val
    return P, C, A


def unit(v):
    n = mp.sqrt(sum(x * x for x in v))
    return [x / n for x in v]


def ray(v, M):
    return float(sum(v[i] * sum(M[i, j] * v[j] for j in range(NM)) for i in range(NM)))


# ---- fixed Gauss-Legendre grid for the (expensive) profile integrals ----
GL_N = 48
_gl_nodes, _gl_weights = leggauss(GL_N)


def gl_on(a, b):
    nodes = [mp.mpf(float(x)) * (b - a) / 2 + (a + b) / 2 for x in _gl_nodes]
    weights = [mp.mpf(float(wv)) * (b - a) / 2 for wv in _gl_weights]
    return nodes, weights


def run_level(X):
    print()
    print("-" * 78)
    print("LEVEL x = %d" % X)
    print("-" * 78)
    L = mp.log(X)
    a_bound = LOG2 + MARGIN
    b_bound = L / 2
    print("  L = log(%d) = %s ; valid taper band |w| in (%s, %s)  [u in (%s, %s)]"
          % (X, mp.nstr(L, 8), mp.nstr(a_bound, 6), mp.nstr(b_bound, 6),
             mp.nstr(mp.e ** a_bound, 6), mp.nstr(mp.e ** b_bound, 6)))
    if a_bound >= b_bound:
        print("  ** window entirely below the u>2 domain -- profile identically 0 at this level **")

    nodes, weights = gl_on(a_bound, b_bound) if a_bound < b_bound else ([], [])
    h_vals = [h_e_tapered(w, a_bound, b_bound) for w in nodes]

    # c_k = 2 * int_{a}^{b} h_e(w) phi_k(w) dw  (factor 2 for the mirrored
    # [-b,-a] half, using evenness of h_e and phi_k for odd k -- proved by
    # direct trig identity: sin(a_k(w+L/2)) is even in w when k is odd).
    c_raw = {}
    for k in EVEN6:
        s = mp.mpf(0)
        for wv, hv, wt in zip(nodes, h_vals, weights):
            s += wt * hv * phi_k(k, wv, L)
        c_raw[k] = 2 * s
    norm2_he = mp.mpf(0)
    for hv, wt in zip(h_vals, weights):
        norm2_he += wt * hv * hv
    norm2_he *= 2

    cvec = [c_raw[k] for k in EVEN6]
    cnorm = mp.sqrt(sum(x * x for x in cvec))
    capture = (cnorm * cnorm) / norm2_he if norm2_he != 0 else mp.mpf(0)
    vproj = unit(cvec) if cnorm != 0 else [mp.mpf(0)] * NM

    print("  c_k (raw projection coefficients):")
    for k, cv in zip(EVEN6, cvec):
        print("    c_%-2d = %s" % (k, mp.nstr(cv, 10)))
    print("  ||h_e||^2 (on window) = %s" % mp.nstr(norm2_he, 10))
    print("  capture = ||proj||^2/||h_e||^2 = %s" % mp.nstr(capture, 10))

    teeth = teeth_for(X, L)
    P, C, A = build_blocks(HALF, X, L, teeth)
    M = P - C + A
    E0, V0 = mp.eigsy(M)
    evs0 = [mp.mpf(E0[i]) for i in range(NM)]
    o0 = sorted(range(NM), key=lambda i: evs0[i])
    v_cert = unit([V0[r, o0[0]] for r in range(NM)])
    m0v = unit([M01(k, -HALF, L) for k in EVEN6])

    W = ray(vproj, M)
    ovl_v = float(abs(sum(vproj[i] * v_cert[i] for i in range(NM))))
    ovl_m0 = float(abs(sum(vproj[i] * m0v[i] for i in range(NM))))
    ovl_modes = {int(k): float(abs(vproj[i])) for i, k in enumerate(EVEN6)}
    max_mode = max(ovl_modes.values()) if ovl_modes else 0.0

    print("  W(g_f) = Rayleigh(v_proj, M(1/2)) = %s" % mp.nstr(W, 10))
    print("  overlap |<v_proj, v_certified>| = %.6f" % ovl_v)
    print("  overlap |<v_proj, m0>|          = %.6f" % ovl_m0)
    print("  overlap per basis mode: " + " ".join(
        "k=%d:%.4f" % (k, ovl_modes[k]) for k in EVEN6))
    print("  max single-mode overlap = %.6f" % max_mode)

    return {
        'X': X, 'L': float(L),
        'a_bound': float(a_bound), 'b_bound': float(b_bound),
        'c_k': {str(k): float(cv) for k, cv in zip(EVEN6, cvec)},
        'norm2_he': float(norm2_he),
        'capture': float(capture),
        'W': float(W),
        'overlap_v': ovl_v,
        'overlap_m0': ovl_m0,
        'overlap_modes': ovl_modes,
        'max_single_mode_overlap': max_mode,
        'v_certified': [float(x) for x in v_cert],
        'm0': [float(x) for x in m0v],
        'v_proj': [float(x) for x in vproj],
    }


levels_data = {}
for X in [5, 13]:
    levels_data[X] = run_level(X)
data['levels'] = {str(k): v for k, v in levels_data.items()}

checks["P-160a W(g_f) > 0 at both levels (x=5,13)"] = bool(
    all(levels_data[X]['W'] > 0 for X in [5, 13]))
checks["P-160b overlap(v_proj,v_certified) > max single-mode overlap, both levels"] = bool(
    all(levels_data[X]['overlap_v'] > levels_data[X]['max_single_mode_overlap'] for X in [5, 13]))

data['runtime_seconds'] = float(time.time() - T0)

print()
print("=" * 78)
nfail = 0
for k, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", k))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks), data['runtime_seconds']))

os.makedirs(OUTDIR, exist_ok=True)
outpath = os.path.join(OUTDIR, "160_profile_transport.json")
with open(outpath, "w") as f:
    json.dump({"checks": {c: bool(val) for c, val in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/160_profile_transport.json")
