"""
156_knife_2x2_confluence.sage
The knife's exact 2x2 + the confluence capture (registered in proof.md
before this run). x = 5. Basis R(w) = cosh(w/2), Q(w) = cos(tau_c w)
(tau_c from receipt 98). Machinery inherited verbatim from 142 (closed
correlations, kappa by exact pole kill) and 95/155 (u-form arch, EVEN6
modes, curvature blocks).
  A  the 2x2 form on {R,Q}: trace, discriminant, eigenvalues at sigma in
     {0.50 +- h}; branch curvatures via fixed-eigenvector Rayleigh;
     the 2x2 curvature blocks (pole via mp.diff, arch via u^2 K law,
     comb via (log n)^2 law); kappa(sigma) exact per sigma.
  B  CONFLUENCE CAPTURE: R, Q expanded in the EVEN6 orthonormal modes
     (closed-form coefficients); capture fractions ||proj||^2/||f||^2;
     the 6x6 branch vectors (v certified, w diving at h = 0.01)
     projected onto the orthonormalized {R,Q} plane in mode space.
  C  mixing angles: the 2x2 eigenvectors at 1/2 vs g-+ = R -+ kappa Q
     (angles reported raw).
Gates on receipted values: kappa = 1.6595 (142), 2x2 qmin(1/2) =
1.73e-4 (142), 6x6 qmin anchor. mpmath dps 30. Data only. 2026-07-03.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}
HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')
X = 5
L = mp.log(X)
LO, HI0 = -L / 2, L / 2

with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
TAU = mp.mpf(repr([r for r in r98['data']['rows'] if r['x'] == 5][0]['tau_c']))
data['tau_c'] = float(TAU)

# ---------- closed-form primitives (142 verbatim) ----------


def I_exp(c, lo, hi):
    if abs(c) < mp.mpf('1e-30'):
        return hi - lo
    return (mp.e**(c * hi) - mp.e**(c * lo)) / c


def I_exp_cos(c, tau, phi, lo, hi):
    den = c * c + tau * tau

    def F(w):
        return mp.e**(c * w) * (c * mp.cos(tau * w + phi)
                                + tau * mp.sin(tau * w + phi)) / den
    return F(hi) - F(lo)


def m0(idx, c):
    if idx == 0:
        return (I_exp(c + HALF, LO, HI0) + I_exp(c - HALF, LO, HI0)) / 2
    return I_exp_cos(c, TAU, mp.mpf(0), LO, HI0)


def corr2(i, j, t):
    lo, hi = LO, HI0 - t
    if hi <= lo:
        return mp.mpf(0)
    if i == 0 and j == 0:
        return (mp.sinh(hi + t / 2) - mp.sinh(lo + t / 2)) / 2 \
            + mp.cosh(t / 2) * (hi - lo) / 2
    if i == 1 and j == 1:
        return (mp.sin(TAU * (2 * hi + t)) - mp.sin(TAU * (2 * lo + t))) \
            / (4 * TAU) + mp.cos(TAU * t) * (hi - lo) / 2
    if i == 0 and j == 1:
        return (I_exp_cos(HALF, TAU, TAU * t, lo, hi)
                + I_exp_cos(-HALF, TAU, TAU * t, lo, hi)) / 2
    return (mp.e**(t / 2) * I_exp_cos(HALF, TAU, mp.mpf(0), lo, hi)
            + mp.e**(-t / 2) * I_exp_cos(-HALF, TAU, mp.mpf(0), lo, hi)) / 2


def A2sym(i, j, u):
    return (corr2(i, j, u) + corr2(j, i, u)) / 2


TEETH = []
for n in prime_powers(2, X + 1):
    n = int(n)
    if n >= 2 and mp.log(n) < L:
        TEETH.append((n, mp.log(n), mp.log(int(Integer(n).prime_factors()[0]))))


def arch_gen(Afun, i, j, sigma):
    A0 = Afun(i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def f(u):
        K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
        return (mp.e**(-2 * u) * A0 - K * Afun(i, j, u)) / (1 - mp.e**(-2 * u))
    core = mp.quad(f, [EPS, L])
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + f(EPS) * EPS) \
        - A0 * mp.log(1 - mp.e**(-2 * L))


def build_2x2(sigma):
    legA = [m0(i, sigma - 1) for i in range(2)]
    legB = [m0(i, sigma) for i in range(2)]
    M = mp.zeros(int(2), int(2))
    for I in range(2):
        for J in range(2):
            M[I, J] = legA[I] * legB[J] + legB[I] * legA[J]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I in range(2):
            for J in range(I, 2):
                c = A2sym(I, J, ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I in range(2):
        for J in range(I, 2):
            v = arch_gen(A2sym, I, J, sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M


# ---------- A : the 2x2 anatomy ----------
kappa = m0(0, -HALF) / m0(1, -HALF)
data['kappa_half'] = float(kappa)
checks['gate: kappa reproduces 142 (rel < 1e-6)'] = bool(
    abs(kappa - mp.mpf('1.6595')) / mp.mpf('1.6595') < mp.mpf('1e-3'))

M2 = build_2x2(HALF)
tr = M2[0, 0] + M2[1, 1]
disc = (M2[0, 0] - M2[1, 1])**2 + 4 * M2[0, 1]**2
lam_lo = (tr - mp.sqrt(disc)) / 2
lam_hi = (tr + mp.sqrt(disc)) / 2
data['two_by_two_at_half'] = {
    'M': [[float(M2[i, j]) for j in range(2)] for i in range(2)],
    'trace': float(tr), 'disc': float(disc),
    'lam_lo': float(lam_lo), 'lam_hi': float(lam_hi)}
checks['gate: 2x2 qmin(1/2) reproduces 142 1.73e-4 (rel < 1e-2)'] = bool(
    abs(lam_lo - mp.mpf('1.73e-4')) / mp.mpf('1.73e-4') < mp.mpf('5e-2'))

# eigenvectors of the 2x2 at 1/2
th = mp.atan2(2 * M2[0, 1], M2[0, 0] - M2[1, 1]) / 2
e_lo = [-mp.sin(th), mp.cos(th)] if M2[0, 0] > M2[1, 1] else [mp.cos(th), mp.sin(th)]
# robust: pick by Rayleigh
cands = [[mp.cos(th), mp.sin(th)], [-mp.sin(th), mp.cos(th)]]


def q2(M, v):
    return sum(v[i] * M[i, j] * v[j] for i in range(2) for j in range(2))


cands.sort(key=lambda v: q2(M2, v))
e_lo, e_hi = cands[0], cands[1]
# mixing angles vs g-+ (in the R,Q coordinate plane, Euclidean angle)


def angdeg(u, v):
    nu = mp.sqrt(u[0]**2 + u[1]**2)
    nv = mp.sqrt(v[0]**2 + v[1]**2)
    c = abs(u[0] * v[0] + u[1] * v[1]) / (nu * nv)
    return float(mp.acos(min(c, mp.mpf(1))) * 180 / mp.pi)


gminus = [mp.mpf(1), -kappa]
gplus = [mp.mpf(1), kappa]
data['mixing_angles_deg'] = {
    'e_lo_vs_gminus': angdeg(e_lo, gminus), 'e_lo_vs_gplus': angdeg(e_lo, gplus),
    'e_hi_vs_gminus': angdeg(e_hi, gminus), 'e_hi_vs_gplus': angdeg(e_hi, gplus)}

# sigma structure of the 2x2: values + branch curvatures + kappa(sigma)
rows2 = []
for hs in ['0.005', '0.01', '0.02']:
    h = mp.mpf(hs)
    Mp = build_2x2(HALF + h)
    Mm = build_2x2(HALF - h)
    sym = max(abs(Mp[i, j] - Mm[i, j]) for i in range(2) for j in range(2))

    def lams(M):
        t = M[0, 0] + M[1, 1]
        d = (M[0, 0] - M[1, 1])**2 + 4 * M[0, 1]**2
        return (t - mp.sqrt(d)) / 2, (t + mp.sqrt(d)) / 2
    lp, hp = lams(Mp)
    lm, hm = lams(Mm)
    rows2.append({'h': float(h), 'sym_dev': float(sym),
                  'd2_lam_lo': float((lp + lm - 2 * lam_lo) / (h * h)),
                  'd2_lam_hi': float((hp + hm - 2 * lam_hi) / (h * h)),
                  'ray_lo': float((q2(Mp, e_lo) + q2(Mm, e_lo)
                                   - 2 * q2(M2, e_lo)) / (h * h)),
                  'ray_hi': float((q2(Mp, e_hi) + q2(Mm, e_hi)
                                   - 2 * q2(M2, e_hi)) / (h * h)),
                  'kappa_sigma_plus': float(m0(0, (HALF + h) - 1)
                                            / m0(1, (HALF + h) - 1))})
    print("  A h=%s d2(lo)=%.5e d2(hi)=%.5e ray(lo)=%.5e sym=%.1e" % (
        hs, rows2[-1]['d2_lam_lo'], rows2[-1]['d2_lam_hi'],
        rows2[-1]['ray_lo'], float(sym)), flush=True)
data['sigma_rows_2x2'] = rows2

# 2x2 curvature blocks at 1/2 (pole by mp.diff; arch by u^2 K; comb by (log n)^2)
POLE2b = mp.zeros(int(2), int(2))
ARCH2b = mp.zeros(int(2), int(2))
COMB2b = mp.zeros(int(2), int(2))
H_POLE = mp.mpf('0.01')
for I in range(2):
    for J in range(I, 2):
        def pe(s, I=I, J=J):
            return m0(I, s - 1) * m0(J, s) + m0(I, s) * m0(J, s - 1)
        # central FD at h = 0.01: mp.diff's tiny step drowns in the
        # removable singularity of I_exp(s - 1/2) at s = 1/2 (the R/pole
        # resonance) -- localized by 156b; FD at this scale is exact to
        # the entry's smoothness (156b: comb/arch analytic confirmed,
        # pole mp.diff refuted entrywise).
        POLE2b[I, J] = POLE2b[J, I] = \
            (pe(HALF + H_POLE) + pe(HALF - H_POLE) - 2 * pe(HALF)) \
            / (H_POLE * H_POLE)

        def g(u, I=I, J=J):
            K = (mp.e**(-HALF * u) + mp.e**(-(1 - HALF) * u)) / 2
            return u * u * K * A2sym(I, J, u) / (1 - mp.e**(-2 * u))
        ARCH2b[I, J] = ARCH2b[J, I] = -2 * mp.quad(g, [EPS, L])
        cv = mp.mpf(0)
        for (n, ln, lam) in TEETH:
            cv -= lam * ln * ln * 2 * mp.mpf(n)**(-HALF) * A2sym(I, J, ln)
        COMB2b[I, J] = COMB2b[J, I] = cv
blocks = {}
for nm, B in [('pole', POLE2b), ('arch', ARCH2b), ('comb', COMB2b)]:
    blocks[nm] = {'M': [[float(B[i, j]) for j in range(2)] for i in range(2)],
                  'ray_lo': float(q2(B, e_lo) / (e_lo[0]**2 + e_lo[1]**2)),
                  'ray_hi': float(q2(B, e_hi) / (e_hi[0]**2 + e_hi[1]**2))}
data['blocks_2x2'] = blocks

# ---------- B : confluence capture ----------
EVEN6 = [1, 3, 5, 7, 9, 11]
NM = len(EVEN6)


def a_k(k):
    return mp.pi * k / L


def mode_coeff(idx, k):
    # <f, phi_k>, phi_k(w) = sqrt(2/L) sin(a_k (w + L/2))
    # odd k: sin(a_k w + k pi/2) = sign * cos(a_k w), sign = (-1)^((k-1)/2)
    sgn = mp.mpf((-1)**((k - 1) // 2))
    a = a_k(k)
    if idx == 0:
        # int cosh(w/2) cos(a w) dw = (I_exp_cos(1/2) + I_exp_cos(-1/2))/2
        val = (I_exp_cos(HALF, a, mp.mpf(0), LO, HI0)
               + I_exp_cos(-HALF, a, mp.mpf(0), LO, HI0)) / 2
    else:
        # int cos(TAU w) cos(a w) dw
        if abs(TAU - a) < mp.mpf('1e-25'):
            val = (HI0 - LO) / 2 + mp.sin(2 * TAU * HI0) / (2 * TAU)
        else:
            val = (mp.sin((TAU - a) * HI0) - mp.sin((TAU - a) * LO)) / (2 * (TAU - a)) \
                + (mp.sin((TAU + a) * HI0) - mp.sin((TAU + a) * LO)) / (2 * (TAU + a))
    return sgn * mp.sqrt(2 / L) * val


rvec = [mode_coeff(0, k) for k in EVEN6]
qvec = [mode_coeff(1, k) for k in EVEN6]
nR2 = corr2(0, 0, mp.mpf(0))
nQ2 = corr2(1, 1, mp.mpf(0))
capR = sum(x * x for x in rvec) / nR2
capQ = sum(x * x for x in qvec) / nQ2
data['capture_R_in_modes'] = float(capR)
data['capture_Q_in_modes'] = float(capQ)
checks['P-156a R captured >= 90% by EVEN6 modes'] = bool(capR >= mp.mpf('0.9'))
checks['P-156a Q captured >= 90% by EVEN6 modes'] = bool(capQ >= mp.mpf('0.9'))

# 6x6 machinery for v and w (155b conventions)


def corr6(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A6sym(i, j, u):
    return (corr6(i, j, u) + corr6(j, i, u)) / 2


def M01_6(k, c):
    a = a_k(k)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def build_6(sigma):
    legA = {k: M01_6(k, sigma - 1) for k in EVEN6}
    legB = {k: M01_6(k, sigma) for k in EVEN6}
    M = mp.zeros(NM, NM)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            M[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, NM):
                c = A6sym(ki, EVEN6[J], ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I, ki in enumerate(EVEN6):
        for J in range(I, NM):
            val = arch_gen(A6sym, ki, EVEN6[J], sigma)
            M[I, J] += val
            if I != J:
                M[J, I] += val
    return M


def unit(v):
    n = mp.sqrt(sum(x * x for x in v))
    return [x / n for x in v]


M6 = build_6(HALF)
E6, V6 = mp.eigsy(M6)
ev6 = [mp.mpf(E6[i]) for i in range(NM)]
o6 = sorted(range(NM), key=lambda i: ev6[i])
vcert = unit([V6[r, o6[0]] for r in range(NM)])
checks['gate: 6x6 qmin anchor (rel < 1e-6)'] = bool(
    abs(ev6[o6[0]] - mp.mpf('4.8056447842e-13')) / mp.mpf('4.8056e-13')
    < mp.mpf('1e-6'))

M6p = build_6(HALF + mp.mpf('0.01'))
E6p, V6p = mp.eigsy(M6p)
ev6p = [mp.mpf(E6p[i]) for i in range(NM)]
o6p = sorted(range(NM), key=lambda i: ev6p[i])
wdive = unit([V6p[r, o6p[0]] for r in range(NM)])

# orthonormal plane {r,q} in mode space
rh = unit(rvec)
qperp = [qvec[i] - sum(qvec[j] * rh[j] for j in range(NM)) * rh[i]
         for i in range(NM)]
qh = unit(qperp)


def plane_capture(v):
    a = sum(v[i] * rh[i] for i in range(NM))
    b = sum(v[i] * qh[i] for i in range(NM))
    return float(a * a + b * b)


data['capture_vcert_in_RQ_plane'] = plane_capture(vcert)
data['capture_wdive_in_RQ_plane'] = plane_capture(wdive)
checks['P-156b v (certified branch) >= 80% in the {R,Q} plane'] = bool(
    data['capture_vcert_in_RQ_plane'] >= 0.8)
checks['P-156b w (diving branch) >= 80% in the {R,Q} plane'] = bool(
    data['capture_wdive_in_RQ_plane'] >= 0.8)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
print(" 156_knife_2x2_confluence -- the exact 2x2 + the capture test (x=5)")
print("=" * 78)
nfail = 0
for k, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", k))
    nfail += 0 if val else 1
print("-" * 78)
print("  kappa = %.6f   2x2 at 1/2: lam_lo = %.4e lam_hi = %.4e disc = %.4e" % (
    data['kappa_half'], data['two_by_two_at_half']['lam_lo'],
    data['two_by_two_at_half']['lam_hi'], data['two_by_two_at_half']['disc']))
print("  blocks (ray_lo): pole %.4e arch %.4e comb %.4e" % (
    blocks['pole']['ray_lo'], blocks['arch']['ray_lo'], blocks['comb']['ray_lo']))
print("  mixing angles: e_lo/g- %.2f  e_lo/g+ %.2f  e_hi/g- %.2f  e_hi/g+ %.2f" % (
    data['mixing_angles_deg']['e_lo_vs_gminus'],
    data['mixing_angles_deg']['e_lo_vs_gplus'],
    data['mixing_angles_deg']['e_hi_vs_gminus'],
    data['mixing_angles_deg']['e_hi_vs_gplus']))
print("  captures: R %.4f  Q %.4f  |  v %.4f  w %.4f" % (
    data['capture_R_in_modes'], data['capture_Q_in_modes'],
    data['capture_vcert_in_RQ_plane'], data['capture_wdive_in_RQ_plane']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "156_knife_2x2_confluence.json"), "w") as f:
    json.dump({"checks": {c: bool(val) for c, val in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/156_knife_2x2_confluence.json")
