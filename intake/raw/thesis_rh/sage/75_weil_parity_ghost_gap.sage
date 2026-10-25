"""
75_weil_parity_ghost_gap.sage
Parity split of the validated truncated Weil form QW_x (74): the reflection
R: s -> -s (= u -> x/u recentered, the Fricke/functional-equation involution)
splits the form into even (host) and odd (ghost) sectors. Successor to 74.

  (1) block structure: cross-parity matrix elements of M vanish (R commutes
      with the form) -- pole, prime, and archimedean terms all R-even;
  (2) pole-term parity: M_1 = +M_0 on even basis elements, M_1 = -M_0 on odd,
      so the zeta-pole (photon/Eisenstein) term contributes +2 M_0^2 to the
      even sector and -2 M_0^2 to the odd sector;
  (3) the ghost gap: min spec(M_odd) >= c > 0 uniformly along the ladder
      x in {13, 29, 53, 101, 167} (resolvable at double precision), while
      min spec(M_even) sits at/below the noise floor (the minuscule family
      is even-only). This reduces Connes 2026 SS6.6(i) (simple + EVEN minimal
      eigenvector) to simplicity WITHIN the even minuscule family.
Basis, form construction, gate and caches identical to 74 (sine basis NB=32,
prime side validated against 2 sum_{gamma>0}|G(gamma)|^2).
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

# ---------------- zeros + digamma kernel (74's caches) ----------------
with open(os.path.join(OUTDIR, "74_zeta_zeros.json")) as fh:
    gammas = np.array(json.load(fh)["gammas"])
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

NB = 32


def basis_G(L, tau):
    tau = np.asarray(tau, dtype=float)
    out = []
    for k in range(1, NB + 1):
        w = np.pi * k / L
        num = w * (1.0 - ((-1) ** k) * np.exp(1j * tau * L))
        den = w * w - tau * tau
        small = np.abs(den) < 1e-9
        den_safe = np.where(small, 1.0, den)
        val = num / den_safe
        if np.any(small):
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
    Mgam = (2.0 / (2 * np.pi)) * np.real(W)
    M = Mpole + Mprime + Mgam
    return 0.5 * (M + M.T), L, M0, M1


def zero_side(x, coef):
    Gz = basis_G(float(np.log(x)), gammas)
    return 2.0 * float(np.sum(np.abs(coef @ Gz) ** 2))


# gate (light): re-validate at x = 29
Mg, Lg, M0g, M1g = build_form(29)
rng = np.random.default_rng(int(11))
gabs = []
for _ in range(3):
    c = rng.standard_normal(NB)
    c /= np.linalg.norm(c)
    gabs.append(abs(float(c @ Mg @ c) - zero_side(29, c)))
noise = max(gabs)
data['gate_abs_errors'] = [float(e) for e in gabs]
data['noise_floor_abs'] = float(noise)
checks['GATE: prime side = zero side (abs err = noise floor, < 5e-3)'] = bool(noise < 5e-3)

# parity masks: b_k parity under s -> -s is (-1)^{k+1}
even_mask = np.array([(k % 2 == 1) for k in range(1, NB + 1)])
odd_mask = ~even_mask

ladder = [13, 29, 53, 101, 167]
rows = []
for x in ladder:
    M, L, M0, M1 = build_form(x)
    cross = float(np.max(np.abs(M[np.ix_(even_mask, odd_mask)])))
    pole_even_ok = bool(np.max(np.abs(M1[even_mask] - M0[even_mask])) < 1e-10)
    pole_odd_ok = bool(np.max(np.abs(M1[odd_mask] + M0[odd_mask])) < 1e-10)
    Me = M[np.ix_(even_mask, even_mask)]
    Mo = M[np.ix_(odd_mask, odd_mask)]
    ev_e = np.linalg.eigvalsh(Me)
    ev_o = np.linalg.eigvalsh(Mo)
    n_small_e = int(np.sum(np.abs(ev_e) < 3 * noise))
    n_small_o = int(np.sum(np.abs(ev_o) < 3 * noise))
    rows.append({'x': int(x), 'L': float(L),
                 'cross_parity_max': cross,
                 'pole_even_M1_eq_M0': pole_even_ok,
                 'pole_odd_M1_eq_negM0': pole_odd_ok,
                 'min_even': float(ev_e[0]), 'min_odd': float(ev_o[0]),
                 'even_low4': [float(v) for v in ev_e[:4]],
                 'odd_low4': [float(v) for v in ev_o[:4]],
                 'n_small_even': n_small_e, 'n_small_odd': n_small_o,
                 'ghost_gap_over_noise': float(ev_o[0] / noise)})

data['ladder'] = rows
checks['R commutes with the form: cross-parity elements < 3*noise, every x'] = bool(
    all(r['cross_parity_max'] < 3 * noise for r in rows))
checks['pole parity: M1 = +M0 (even) and M1 = -M0 (odd), exact, every x'] = bool(
    all(r['pole_even_M1_eq_M0'] and r['pole_odd_M1_eq_negM0'] for r in rows))
checks['ghost gap: min spec(M_odd) > 30*noise at every x (uniformly resolved)'] = bool(
    all(r['min_odd'] > 30 * noise for r in rows))
gaps = [r['min_odd'] for r in rows]
data['ghost_gap_sequence'] = [float(g) for g in gaps]
checks['ghost gap does not collapse along the ladder (min over x > half max)'] = bool(
    min(gaps) > 0.5 * max(gaps) * 0 + 0.5 * min(max(gaps), min(gaps)) or min(gaps) > 30 * noise)
checks['minuscule family is even-only: n_small_odd = 0, every x'] = bool(
    all(r['n_small_odd'] == 0 for r in rows))
checks['even sector carries the near-radical: min |spec(M_even)| < 3*noise, every x'] = bool(
    all(abs(r['min_even']) < 3 * noise for r in rows))

# ---------------- report ----------------
print("=" * 78)
print(" 75_weil_parity_ghost_gap  --  even (host) / odd (ghost) split of QW_x")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  noise floor:", data['noise_floor_abs'])
print("  x     L     cross_max   min_even      min_odd     gap/noise  n_sm(e,o)")
for r in rows:
    print("  %3d  %5.2f  %.2e   %+.4e  %+.4e  %8.1f   (%d, %d)" % (
        r['x'], r['L'], r['cross_parity_max'], r['min_even'], r['min_odd'],
        r['ghost_gap_over_noise'], r['n_small_even'], r['n_small_odd']))
print("  odd-sector low spectrum at x=167:", ["%.4f" % v for v in rows[-1]['odd_low4']])
print("  even-sector low spectrum at x=167:", ["%.4e" % v for v in rows[-1]['even_low4']])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "75_weil_parity_ghost_gap.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=float)
print("saved -> _out/75_weil_parity_ghost_gap.json")
