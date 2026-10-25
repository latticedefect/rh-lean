"""
91_arch_matsubara_mirror.sage
Exact structural decomposition of the truncated Weil form QW_x (even sector, x = 5),
from the u-form representation of script 90:
  A  TOWER: the archimedean term equals the digamma partial-fraction tower
       Arch(i,j) = (-gamma - ln pi) A(0) + sum_{m>=0} [ A(0)/(m+1) - 2 LA(2m+1/2) ],
     LA(s) = int_0^L e^{-s u} A_sym(u) du  -- modes at s_m = 2m + 1/2 (the distances
     of Gamma_R's poles / the trivial-zero ladder from the critical line), each mode
     a (counterterm - resolvent) pair.  Verified against 90's u-form, all 21 entries.
  B  MIRROR: the pole kernel 2 cosh((w-w')/2) (difference kernel) acts on the parity
     sectors as +/- the image kernel 2 cosh((w+w')/2):  M1 = +M0 on even modes,
     M1 = -M0 on odd (w = sigma - L/2; mirror at w = 0 <-> u = 1, the Fricke fixed
     point).  Pole matrix: difference-form == +image-form on even block, == -image-form
     on odd block, exact.
  C  HALF-LINE: each tower mode restricted to even test functions is the half-line
     NEUMANN resolvent: full-window <g, e^{-s|w-w'|} g> = 2 * half-window
     <g, e^{-s|w-w'|} + e^{-s(w+w')} g>, checked at s = 1/2 and 5/2.
  D  REBUILD: QW_5 (even 6x6) with the tower archimedean reproduces 90's u-form
     eigenvalues, including the bottom 4.8115e-13.
  E  ANATOMY: the constrained minimizer's energy decomposed -- pole / primes / tower
     (with per-mode contributions m = 0..9 and tail) at the 1e-13 balance point.
mpmath dps 30 (C at dps 15).  OUTPUT: data only.  Date 2026-07-02.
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
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}

X = 5
L = mp.log(X)
EVEN = [1, 3, 5, 7, 9, 11]
ODD = [2, 4, 6, 8, 10, 12]
NEB = len(EVEN)


def a_k(k):
    return mp.pi * k / L


def M01(k, c):
    a = a_k(k)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-32'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A_sym(i, j, u):
    return (corr(i, j, u) + corr(j, i, u)) / 2


# ---------------- archimedean, u-form (90's reference) ----------------
def arch_u(i, j):
    A0 = A_sym(i, j, mp.mpf(0))

    def f(u):
        return (mp.e**(-2 * u) * A0 - mp.e**(-u / 2) * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
    eps = mp.mpf('1e-10')
    core = mp.quad(f, [eps, L])
    patch = f(eps) * eps
    tail = -A0 * mp.log(1 - mp.e**(-2 * L))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail


# ---------------- archimedean, tower form ----------------
def LA(i, j, s):
    return mp.quad(lambda u: mp.e**(-s * u) * A_sym(i, j, u), [0, L])


def arch_tower(i, j):
    # nsum Richardson on the m^-2 tail is dps-fragile (silent 4.4e-5 error observed at
    # dps 30; correct at dps 25, cross-checked vs u-form and tau-form) -- pin it to the
    # verified working precision. Receipt-grade exact tail (digamma telescope) is the
    # certificate script's job.
    A0 = A_sym(i, j, mp.mpf(0))

    def bracket(m):
        return A0 / (m + 1) - 2 * LA(i, j, 2 * m + mp.mpf(1) / 2)
    with mp.workdps(25):
        tow = mp.nsum(bracket, [0, mp.inf])
    return (-mp.euler - mp.log(mp.pi)) * A0 + tow


# ---------------- A : tower == u-form, all 21 even-sector entries ----------------
devA = []
ARCH_T = {}
for I in range(NEB):
    for J in range(I, NEB):
        ki, kj = EVEN[I], EVEN[J]
        t_val = arch_tower(ki, kj)
        u_val = arch_u(ki, kj)
        ARCH_T[(I, J)] = t_val
        devA.append(float(abs(t_val - u_val)))
        print("  A (%d,%d) dev %.2e  (%.0fs)" % (ki, kj, devA[-1], time.time() - T0),
              flush=True)
data['tower_vs_uform_maxdev'] = max(devA)
checks['A  arch = digamma tower (s_m = 2m+1/2), 21/21 entries (dev < 1e-14)'] = bool(
    max(devA) < 1e-14)

# ---------------- B : pole difference-kernel == +/- image kernel by parity --------
M0e = {k: M01(k, mp.mpf(-1) / 2) for k in EVEN}
M1e = {k: M01(k, mp.mpf(1) / 2) for k in EVEN}
M0o = {k: M01(k, mp.mpf(-1) / 2) for k in ODD}
M1o = {k: M01(k, mp.mpf(1) / 2) for k in ODD}
parity_even = max(abs(M1e[k] - M0e[k]) for k in EVEN)
parity_odd = max(abs(M1o[k] + M0o[k]) for k in ODD)
# difference-form P = M0 M1^T + M1 M0^T ; image-form P_img = M0 M0^T + M1 M1^T
dev_img_even = mp.mpf(0)
dev_img_odd = mp.mpf(0)
for a in EVEN:
    for b in EVEN:
        diff_f = M0e[a] * M1e[b] + M1e[a] * M0e[b]
        img_f = M0e[a] * M0e[b] + M1e[a] * M1e[b]
        dev_img_even = max(dev_img_even, abs(diff_f - img_f))
for a in ODD:
    for b in ODD:
        diff_f = M0o[a] * M1o[b] + M1o[a] * M0o[b]
        img_f = M0o[a] * M0o[b] + M1o[a] * M1o[b]
        dev_img_odd = max(dev_img_odd, abs(diff_f + img_f))
data['mirror'] = {'M1_minus_M0_even': float(parity_even),
                  'M1_plus_M0_odd': float(parity_odd),
                  'pole_diff_vs_image_even': float(dev_img_even),
                  'pole_diff_vs_neg_image_odd': float(dev_img_odd)}
checks['B  mirror: M1 = +M0 (even) / -M0 (odd); pole difference-form = +/- image-form'] = bool(
    parity_even < mp.mpf('1e-35') and parity_odd < mp.mpf('1e-35')
    and dev_img_even < mp.mpf('1e-35') and dev_img_odd < mp.mpf('1e-35'))


# ---------------- C : tower modes = half-line Neumann resolvent on even g ---------
def phi(k, sig):
    return mp.sqrt(2 / L) * mp.sin(a_k(k) * sig)


def E_full(i, j, s):
    # centered w = sigma - L/2 in [-L/2, L/2]
    def f(w, wp):
        return phi(i, w + L / 2) * phi(j, wp + L / 2) * mp.e**(-s * abs(w - wp))
    return mp.quad(f, [-L / 2, 0, L / 2], [-L / 2, 0, L / 2])


def E_neumann_half(i, j, s):
    def f(w, wp):
        return phi(i, w + L / 2) * phi(j, wp + L / 2) * \
            (mp.e**(-s * abs(w - wp)) + mp.e**(-s * (w + wp)))
    return 2 * mp.quad(f, [0, L / 2], [0, L / 2])


devC = []
mp.mp.dps = 15
for (i, j) in [(1, 1), (1, 3), (3, 5)]:
    for s in [mp.mpf(1) / 2, mp.mpf(5) / 2]:
        devC.append(float(abs(E_full(i, j, s) - E_neumann_half(i, j, s))))
        print("  C (%d,%d) s=%s dev %.2e  (%.0fs)" % (i, j, mp.nstr(s, 3), devC[-1],
                                                      time.time() - T0), flush=True)
mp.mp.dps = 30
data['neumann_halfline_maxdev'] = max(devC)
checks['C  even-sector tower mode = half-line NEUMANN resolvent (dps 15, dev < 1e-10)'] = bool(
    max(devC) < 1e-10)

# ---------------- D : rebuild QW_5 even sector with the tower arch ----------------
M = mp.zeros(NEB, NEB)
for I, ki in enumerate(EVEN):
    for J, kj in enumerate(EVEN):
        M[I, J] = M0e[ki] * M1e[kj] + M1e[ki] * M0e[kj]
PRIMES_M = mp.zeros(NEB, NEB)
for n in prime_powers(2, X + 1):
    n = int(n)
    if n < 2:
        continue
    ln = mp.log(n)
    if ln >= L:
        continue
    lam = mp.log(int(Integer(n).prime_factors()[0]))
    wgt = 2 * lam / mp.sqrt(n)
    for I, ki in enumerate(EVEN):
        for J, kj in enumerate(EVEN):
            if J >= I:
                c = A_sym(ki, kj, ln)
                PRIMES_M[I, J] += wgt * c
                if I != J:
                    PRIMES_M[J, I] += wgt * c
ARCH_M = mp.zeros(NEB, NEB)
for I in range(NEB):
    for J in range(I, NEB):
        ARCH_M[I, J] = ARCH_T[(I, J)]
        if I != J:
            ARCH_M[J, I] = ARCH_T[(I, J)]
POLE_M = mp.matrix(M.tolist())
for I in range(NEB):
    for J in range(NEB):
        M[I, J] = M[I, J] - PRIMES_M[I, J] + ARCH_M[I, J]

ev = mp.eigsy(mp.matrix([[M[i, j] for j in range(NEB)] for i in range(NEB)]),
              eigvals_only=True)
ev = sorted([mp.mpf(e) for e in ev])
ev90 = [4.811542925432079e-13, 1.770007511079809e-08, 5.400313902443618e-05,
        0.020478985080951338, 1.4190974182463179, 1.7526034272119944]
data['even_eigs_tower'] = [float(e) for e in ev]
data['even_eigs_90_uform'] = ev90
data['qmin_tower_str'] = mp.nstr(ev[0], 20)
checks['D  QW_5 even rebuilt from the tower matches 90 (qmin abs < 5e-15; rungs rel < 1e-6)'] = bool(
    abs(ev[0] - mp.mpf('4.811542925432079e-13')) < mp.mpf('5e-15') and
    all(abs(ev[r] - mp.mpf(repr(ev90[r]))) / mp.mpf(repr(ev90[r])) < mp.mpf('1e-6')
        for r in range(1, NEB)))

# ---------------- E : the minimizer's anatomy at the balance point ----------------
Mm = mp.matrix([[M[i, j] for j in range(NEB)] for i in range(NEB)])
Ef, Vf = mp.eigsy(Mm)
m0v = mp.matrix([M0e[k] for k in EVEN])
csol = mp.zeros(NEB, int(1))
for i in range(NEB):
    vi = Vf[:, i]
    pr = sum(vi[r] * m0v[r] for r in range(NEB))
    for r in range(NEB):
        csol[r] += (pr / Ef[i]) * vi[r]
scal = sum(csol[r] * m0v[r] for r in range(NEB))
cmin = [csol[r] / scal for r in range(NEB)]


def qform(A, v):
    return sum(v[i] * A[i, j] * v[j] for i in range(NEB) for j in range(NEB))


q_tot = qform(Mm, cmin)
q_pole = qform(POLE_M, cmin)
q_primes = qform(PRIMES_M, cmin)
q_arch = qform(ARCH_M, cmin)
# per-mode tower contributions on the minimizer
Amin0 = sum(cmin[I] * cmin[J] * A_sym(EVEN[I], EVEN[J], mp.mpf(0))
            for I in range(NEB) for J in range(NEB))


def LA_min(s):
    return mp.quad(lambda u: mp.e**(-s * u) *
                   sum(cmin[I] * cmin[J] * A_sym(EVEN[I], EVEN[J], u)
                       for I in range(NEB) for J in range(NEB)), [0, L])


modes = []
for m in range(10):
    modes.append(Amin0 / (m + 1) - 2 * LA_min(2 * m + mp.mpf(1) / 2))
with mp.workdps(25):
    tow_min = mp.nsum(lambda m: Amin0 / (m + 1) - 2 * LA_min(2 * m + mp.mpf(1) / 2),
                      [0, mp.inf])
q_arch_min = (-mp.euler - mp.log(mp.pi)) * Amin0 + tow_min
data['minimizer_anatomy'] = {
    'q_total': float(q_tot), 'q_total_str': mp.nstr(q_tot, 20),
    'pole': float(q_pole), 'primes': float(q_primes), 'arch': float(q_arch),
    'A0_min': float(Amin0),
    'arch_const_term': float((-mp.euler - mp.log(mp.pi)) * Amin0),
    'tower_sum': float(tow_min),
    'tower_modes_m0_to_m9': [float(v) for v in modes],
    'tower_tail_m10_up': float(tow_min - sum(modes)),
    'balance_residual': float(abs(q_pole - q_primes + q_arch_min - q_tot))}
checks['E  anatomy exact: pole - primes + arch(tower) = q_min on the minimizer'] = bool(
    abs(q_pole - q_primes + q_arch_min - q_tot) < mp.mpf('1e-25') * max(abs(q_pole), 1))

print("=" * 78)
print(" 91_arch_matsubara_mirror -- tower + mirror decomposition of QW_5 (even)")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  tower vs u-form max dev (21 entries): %.2e" % data['tower_vs_uform_maxdev'])
print("  neumann half-line max dev:            %.2e" % data['neumann_halfline_maxdev'])
print("  even eigenvalues (tower):", ["%.4e" % e for e in data['even_eigs_tower']])
print("  qmin (tower, 20 digits): %s" % data['qmin_tower_str'])
an = data['minimizer_anatomy']
print("  minimizer: q = %.4e | pole %+.6e  primes %+.6e  arch %+.6e" % (
    an['q_total'], an['pole'], -an['primes'], an['arch']))
print("             arch = const %+.6e + tower %+.6e" % (
    an['arch_const_term'], an['tower_sum']))
print("             tower modes m=0..9:", ["%+.3e" % v for v in an['tower_modes_m0_to_m9']])
print("             tail (m>=10): %+.3e" % an['tower_tail_m10_up'])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "91_arch_matsubara_mirror.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/91_arch_matsubara_mirror.json")
