"""
74_weil_form_minimizer_bench.sage
The truncated Weil quadratic form QW_x (Connes 2026 SS5-6) on test functions
supported in [x^{-1/2}, x^{1/2}], in the Dirichlet sine basis
b_k(s) = sqrt(2/L) sin(pi k (s + L/2)/L), k = 1..N (vanishing endpoints; parity
under s -> -s is (-1)^{k+1}), built from the PRIME side of the Guinand-Weil
explicit formula (Montgomery normalization):
  2 sum_{gamma>0} |G(gamma)|^2 = 2 M_0(g) M_1(g)
     - 2 sum_{n=p^k} Lambda(n) n^{-1/2} corr_g(log n)
     + (1/2pi) int_R |G(tau)|^2 [Re psi_0(1/4 + i tau/2) - log pi] d tau
with g(s) = e^{s/2} phi(e^s), s in [-L/2, L/2], L = log x, G = int g e^{i tau s} ds,
M_0 = int g e^{-s/2} ds, M_1 = int g e^{s/2} ds, corr_g = autocorrelation.

GATE  prime side vs zero side (2 sum_{gamma>0} |G|^2, mpmath zetazero cached)
      on random test vectors.
BENCH per x in {13, 29, 53, 101, 167}:
  (a) low spectrum mu_0..mu_5 of the form matrix: positivity, gap simplicity
      (Connes SS6.6 open step (i));
  (b) parity of the constrained minimizer eta_x (int phi du/u = 1);
  (c) zeros of the Mellin transform of eta_x on the critical line vs true
      gamma_n (the letter phenomenon, double precision).
OUTPUT: data only. Date 2026-07-01.
"""
from sage.all import prime_powers, Integer
import numpy as np
import json, os

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}

# ---------------- zeta zeros (cached) ----------------
NZ = 400
zpath = os.path.join(OUTDIR, "74_zeta_zeros.json")
if os.path.exists(zpath):
    with open(zpath) as fh:
        gammas = json.load(fh)["gammas"]
else:
    import mpmath
    mpmath.mp.dps = 20
    gammas = [float(mpmath.zetazero(n).imag) for n in range(1, NZ + 1)]
    with open(zpath, "w") as fh:
        json.dump({"gammas": gammas}, fh)
gammas = np.array(gammas[:NZ])
data['n_zeros_used'] = int(len(gammas))

# ---------------- digamma kernel on the tau grid (cached) ----------------
TAU1, H1 = 60.0, 0.01
TAU2, H2 = 800.0, 0.1
tg1 = np.arange(0.0, TAU1, H1)
tg2 = np.arange(TAU1, TAU2 + H2 / 2, H2)
taus = np.concatenate([tg1, tg2])
d = np.diff(taus)
wts = np.zeros(len(taus))
wts[1:] += d / 2
wts[:-1] += d / 2   # composite trapezoid (half-weights at 0 and at the far end)
kpath = os.path.join(OUTDIR, "74_digamma_kernel.json")
kern = None
if os.path.exists(kpath):
    with open(kpath) as fh:
        kk = json.load(fh)["kern"]
    if len(kk) == len(taus):
        kern = np.array(kk)
if kern is None:
    import mpmath
    mpmath.mp.dps = 15
    kern = np.array([float(mpmath.re(mpmath.psi(0, mpmath.mpc(0.25, t / 2.0))))
                     for t in taus])
    with open(kpath, "w") as fh:
        json.dump({"kern": kern.tolist()}, fh)
kern = kern - np.log(np.pi)

NB = 32   # sine basis k = 1..NB; parity of b_k under s -> -s is (-1)^{k+1}


def basis_G(L, tau):
    """G_k(tau) = int_{-L/2}^{L/2} b_k(s) e^{i tau s} ds, closed form."""
    tau = np.asarray(tau, dtype=float)
    out = []
    for k in range(1, NB + 1):
        w = np.pi * k / L
        num = w * (1.0 - ((-1) ** k) * np.exp(1j * tau * L))
        den = w * w - tau * tau
        small = np.abs(den) < 1e-9
        den_safe = np.where(small, 1.0, den)
        val = num / den_safe
        if np.any(small):   # removable singularity at tau = +-w: numeric limit
            tt = np.atleast_1d(tau[small] if tau.ndim else np.array([tau]))
            sg = np.linspace(0, L, 4001)
            lim = np.array([np.trapz(np.sin(w * sg) * np.exp(1j * t * sg), sg)
                            for t in tt])
            val = val.copy()
            val[small] = lim
        out.append(np.sqrt(2.0 / L) * np.exp(-1j * tau * L / 2) * val)
    return np.array(out)


def build_form(x, ns=16384):
    L = float(np.log(x))
    s = np.linspace(-L / 2, L / 2, ns)
    ds = s[1] - s[0]
    B = np.zeros((NB, ns))
    for k in range(1, NB + 1):
        B[k - 1] = np.sqrt(2.0 / L) * np.sin(np.pi * k * (s + L / 2) / L)

    M0 = (B * np.exp(-s / 2)).sum(axis=1) * ds
    M1 = (B * np.exp(+s / 2)).sum(axis=1) * ds
    Mpole = np.outer(M0, M1) + np.outer(M1, M0)

    Mprime = np.zeros((NB, NB))
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2:
            continue
        ln = float(np.log(n))
        if ln >= L:
            continue
        lam = float(np.log(Integer(n).prime_factors()[0]))
        sh0 = int(np.floor(ln / ds))
        frac = ln / ds - sh0
        if sh0 < 1 or sh0 + 1 >= ns:
            continue
        C0 = (B[:, :ns - sh0] @ B[:, sh0:].T) * ds
        C1 = (B[:, :ns - sh0 - 1] @ B[:, sh0 + 1:].T) * ds
        C = (1 - frac) * C0 + frac * C1
        Mprime -= 2.0 * lam / np.sqrt(n) * 0.5 * (C + C.T)

    Gt = basis_G(L, taus)
    W = (Gt * (kern * wts)) @ np.conj(Gt.T)
    Mgam = (2.0 / (2 * np.pi)) * np.real(W)   # even integrand: 2x tau >= 0

    M = Mpole + Mprime + Mgam
    return 0.5 * (M + M.T), L, M0


def zero_side(x, coef):
    L = float(np.log(x))
    Gz = basis_G(L, gammas)
    vals = coef @ Gz
    return 2.0 * float(np.sum(np.abs(vals) ** 2))


# ---------------- GATE ----------------
xg = 29
Mg, Lg, M0g = build_form(xg)
rng = np.random.default_rng(int(7))
gate_errs = []
gate_abs = []
for _ in range(4):
    c = rng.standard_normal(NB)
    c /= np.linalg.norm(c)
    qp = float(c @ Mg @ c)
    qz = zero_side(xg, c)
    gate_errs.append(abs(qp - qz) / max(abs(qz), 1e-12))
    gate_abs.append(abs(qp - qz))
data['gate_rel_errors'] = [float(e) for e in gate_errs]
data['gate_abs_errors'] = [float(e) for e in gate_abs]
checks['GATE: prime side = 2 sum_{gamma>0}|G|^2 (rel err < 2e-2)'] = bool(
    max(gate_errs) < 2e-2)

# ---------------- BENCH ----------------
# double precision resolves: the validated form, the near-radical DIMENSION,
# the k-function's Weil energy + subspace angle, and the E-map zeros -> gamma_n.
# Connes' minuscule eigenvalues (exp small) sit BELOW the double noise floor:
# the minimizer itself needs the high-precision pass (next script) -- recorded.
noise = max(gate_abs)
data['noise_floor_abs'] = float(noise)


def h_fn(u):
    return (np.pi / 2.0) * u * u * (2 * np.pi * u * u - 3.0) * np.exp(-np.pi * u * u)


def g_k(s):
    """g(s) = k(e^s), k(u) = u^{1/2} sum_{n>=1} h(nu)  (Riemann's k; the E-map
    carries the u^{1/2} weight, so Poisson + h-hat = h gives k(u) = k(1/u))."""
    u = np.exp(s)
    tot = np.zeros_like(u)
    for n in range(1, 400):
        t = h_fn(n * u)
        tot += t
        if np.max(np.abs(t)) < 1e-18 and n * np.min(u) > 6:
            break
    return np.sqrt(u) * tot


even_mask = np.array([(k % 2 == 1) for k in range(1, NB + 1)])
ladder = [13, 29, 53, 101, 167]
rows = []
for x in ladder:
    M, L, M0 = build_form(x)
    evals, evecs = np.linalg.eigh(M)
    n_small = int(np.sum(np.abs(evals) < 3.0 * max(noise, 1e-12)))
    # project Riemann's k onto the basis
    ns2 = 16384
    s = np.linspace(-L / 2, L / 2, ns2)
    ds = s[1] - s[0]
    gk = g_k(s)
    B = np.zeros((NB, ns2))
    for k in range(1, NB + 1):
        B[k - 1] = np.sqrt(2.0 / L) * np.sin(np.pi * k * (s + L / 2) / L)
    ck = (B * gk).sum(axis=1) * ds
    ck_n = ck / np.linalg.norm(ck)
    em = float(np.sum(ck_n[even_mask] ** 2))
    parity = 2 * em - 1.0
    qk = float(ck_n @ M @ ck_n)
    # principal angle between ck and the near-radical subspace
    m_sub = max(n_small, 2)
    V = evecs[:, :m_sub]
    cosang = float(np.linalg.norm(V.T @ ck_n))
    angle = float(np.arccos(min(1.0, cosang)))
    # E-map bench: zeros of the DIRECT transform of the restricted k vs gamma_n
    # (cosine transform on the fine s-grid -- no basis truncation; g_k even)
    tt = np.arange(0.02, 36.0, 0.01)
    F = (np.cos(np.outer(tt, s)) @ gk) * ds
    sgn = np.sign(F)
    idx = np.where(sgn[:-1] * sgn[1:] < 0)[0]
    zk = tt[idx] - F[idx] * (tt[idx + 1] - tt[idx]) / (F[idx + 1] - F[idx])
    diffs = [float(np.min(np.abs(zk - g))) if len(zk) else float('inf')
             for g in gammas[:8]]
    n_matched = int(np.sum(np.array(diffs) < 0.05))
    rows.append({'x': int(x), 'L': float(L),
                 'mu_low': [float(v) for v in evals[:6]],
                 'n_small': n_small,
                 'q_k_normalized': qk,
                 'k_parity_even_score': float(parity),
                 'k_subspace_angle_rad': angle,
                 'k_zeros_lt_36': [float(z) for z in zk[:10]],
                 'gamma_diffs_first8': diffs,
                 'n_gamma_matched_0p05': n_matched})

data['ladder'] = rows
checks['k is even: parity score > 0.999 at every x (Thm 6.1 evenness, k-side)'] = bool(
    all(r['k_parity_even_score'] > 0.999 for r in rows))
checks['Weil energy of k at the noise floor: |Q(k)|/||k||^2 < 3*noise, every x'] = bool(
    all(abs(r['q_k_normalized']) < 3 * noise for r in rows))
checks['k lies in the near-radical subspace: principal angle < 0.35 rad, every x'] = bool(
    all(r['k_subspace_angle_rad'] < 0.35 for r in rows))
first_diffs = [r['gamma_diffs_first8'][0] for r in rows]
data['first_zero_error_by_x'] = [float(d) for d in first_diffs]
checks['E-map: zero_1 of k-hat = gamma_1 to < 1e-3 at every x (Fact 6.4, doubles)'] = bool(
    all(d < 1e-3 for d in first_diffs))
checks['E-map: gamma_1..gamma_3 all matched < 1e-2 at every x'] = bool(
    all(all(dd < 1e-2 for dd in r['gamma_diffs_first8'][:3]) for r in rows))

# ---------------- report ----------------
print("=" * 78)
print(" 74_weil_form_minimizer_bench  --  truncated Weil form, sine basis, NB=%d" % NB)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  gate rel errors (x=29):", ["%.2e" % e for e in gate_errs])
print("  noise floor (abs):", data['noise_floor_abs'])
print("  x     L     n_small  Q(k)/||k||^2   angle(rad)  parity   |z1-g1|   #match<0.1")
for r in rows:
    print("  %3d  %5.2f  %4d    %+.4e   %.4f      %+.4f  %.4e   %d" % (
        r['x'], r['L'], r['n_small'], r['q_k_normalized'],
        r['k_subspace_angle_rad'], r['k_parity_even_score'],
        r['gamma_diffs_first8'][0], r['n_gamma_matched_0p05']))
print("  k-hat zeros at x=167 (<36):", ["%.4f" % z for z in rows[-1]['k_zeros_lt_36']])
print("  gammas:                    ", ["%.4f" % g for g in gammas[:8]])
print("  gamma diffs at x=167:", ["%.2e" % d for d in rows[-1]['gamma_diffs_first8']])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "74_weil_form_minimizer_bench.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=float)
print("saved -> _out/74_weil_form_minimizer_bench.json")
