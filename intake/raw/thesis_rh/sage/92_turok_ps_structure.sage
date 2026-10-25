"""
92_turok_ps_structure.sage
Three exact structural tests on the truncated Weil quadratic form QW_5 (even
sector, 6x6, Dirichlet sine modes k in EVEN = [1,3,5,7,9,11] on [0,L], L = log 5),
M = POLE - PRIMES + ARCH, with ARCH built via the digamma partial-fraction tower
of script 91 (mode sum over s_m = 2m+1/2), at mpmath dps 30 (script 90's
precision, construction helpers a_k/M01/corr/A_sym/prime-loop copied from 90).
  TEST 1  per-mode host-ghost ledger: eigenvalues/inertia of each tower mode
          matrix B_m, m = 0..19, plus the summed tail T_20 = sum_{m>=20} B_m
          (computed independently via nsum on [20, inf], not by subtraction);
          cross-check that CONST + sum(B_0..19) + T_20 reconstructs ARCH, with
          ARCH computed independently (one-shot nsum on [0, inf] per entry).
  TEST 2  inertia bookkeeping (Krein-type) on M, M-POLE (= ARCH-PRIMES), ARCH,
          PRIMES, and the tower-only part ARCH-PRIMES+(gamma+ln pi)*I; for
          M-POLE, the overlap of every eigendirection with m0 = (M0[k])_{k in
          EVEN} and with the constrained minimizer c_min = M^{-1} m0 /
          <M^{-1} m0, m0> (script 76's method); POLE identified against
          2*outer(m0,m0) on the even block.
  TEST 3  generalized eigenvalue pencil M v = mu K v against the diagonal
          Schrodinger operator K = diag(a_k^2 + 1/4) (and K2 = diag(a_k^2)),
          solved as the symmetric matrix K^{-1/2} M K^{-1/2}.
OUTPUT: data only. Date 2026-07-02.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T_START = time.time()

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
NEB = len(EVEN)
TOL = mp.mpf('1e-25')
NM = 20

# ---------------- construction helpers (copied exactly from 90 / 91) ----------------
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
        if abs(w) < mp.mpf('1e-25'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))

def A_sym(i, j, u):
    return (corr(i, j, u) + corr(j, i, u)) / 2

def LA(i, j, s):
    return mp.quad(lambda u: mp.e**(-s * u) * A_sym(i, j, u), [0, L])

def bracket(i, j, m):
    A0 = A_sym(i, j, mp.mpf(0))
    return A0 / (m + 1) - 2 * LA(i, j, 2 * m + mp.mpf(1) / 2)

def arch_tower(i, j):
    A0 = A_sym(i, j, mp.mpf(0))
    tow = mp.nsum(lambda m: bracket(i, j, m), [0, mp.inf])
    return (-mp.euler - mp.log(mp.pi)) * A0 + tow

def inertia_counts(ev, tol=TOL):
    npos = sum(1 for e in ev if e > tol)
    nneg = sum(1 for e in ev if e < -tol)
    nzero = len(ev) - npos - nneg
    return int(npos), int(nneg), int(nzero)

def eig_inertia(Amat, tol=TOL):
    ev = sorted([mp.mpf(e) for e in mp.eigsy(Amat, eigvals_only=True)])
    npos, nneg, nzero = inertia_counts(ev, tol)
    return ev, npos, nneg, nzero

# ---------------- build POLE, PRIMES, ARCH, M (even sector, x = 5) ----------------
M0 = {k: M01(k, mp.mpf(-1) / 2) for k in EVEN}
M1 = {k: M01(k, mp.mpf(1) / 2) for k in EVEN}
m0v = mp.matrix([M0[k] for k in EVEN])

POLE = mp.zeros(NEB, NEB)
for I, ki in enumerate(EVEN):
    for J, kj in enumerate(EVEN):
        POLE[I, J] = M0[ki] * M1[kj] + M1[ki] * M0[kj]

PRIMES = mp.zeros(NEB, NEB)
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
                PRIMES[I, J] += wgt * c
                if I != J:
                    PRIMES[J, I] += wgt * c

A0M = mp.zeros(NEB, NEB)
for I, ki in enumerate(EVEN):
    for J, kj in enumerate(EVEN):
        A0M[I, J] = A_sym(ki, kj, mp.mpf(0))

t_arch0 = time.time()
ARCH = mp.zeros(NEB, NEB)
for I, ki in enumerate(EVEN):
    for J in range(I, NEB):
        kj = EVEN[J]
        tp0 = time.time()
        v = arch_tower(ki, kj)
        ARCH[I, J] = v
        if J != I:
            ARCH[J, I] = v
        print("  ARCH(%d,%d) = %s   (%.2fs)" % (ki, kj, mp.nstr(v, 15), time.time() - tp0))
data['arch_build_seconds'] = float(time.time() - t_arch0)

M = mp.zeros(NEB, NEB)
for I in range(NEB):
    for J in range(NEB):
        M[I, J] = POLE[I, J] - PRIMES[I, J] + ARCH[I, J]

data['EVEN'] = [int(k) for k in EVEN]
data['L'] = float(L)
data['dps'] = int(mp.mp.dps)

# =====================================================================
# TEST 1 -- per-mode host-ghost ledger
# =====================================================================
mode_table = []
Bsum = mp.zeros(NEB, NEB)
for m in range(NM):
    Bm = mp.zeros(NEB, NEB)
    for I, ki in enumerate(EVEN):
        for J in range(I, NEB):
            kj = EVEN[J]
            v = bracket(ki, kj, m)
            Bm[I, J] = v
            if J != I:
                Bm[J, I] = v
    for I in range(NEB):
        for J in range(NEB):
            Bsum[I, J] += Bm[I, J]
    ev, npos, nneg, nzero = eig_inertia(Bm)
    mode_table.append({
        'm': int(m),
        'min_eig': float(ev[0]), 'max_eig': float(ev[-1]),
        'n_pos': npos, 'n_neg': nneg, 'n_zero': nzero,
        'eigenvalues': [float(e) for e in ev],
    })
    print("  T1 mode m=%2d  min=%s max=%s (n_pos=%d n_neg=%d)" % (
        m, mp.nstr(ev[0], 10), mp.nstr(ev[-1], 10), npos, nneg))

t_tail0 = time.time()
Tail = mp.zeros(NEB, NEB)
for I, ki in enumerate(EVEN):
    for J in range(I, NEB):
        kj = EVEN[J]
        tp0 = time.time()
        v = mp.nsum(lambda m: bracket(ki, kj, m), [NM, mp.inf])
        Tail[I, J] = v
        if J != I:
            Tail[J, I] = v
        print("  TAIL(%d,%d) = %s   (%.2fs)" % (ki, kj, mp.nstr(v, 15), time.time() - tp0))
data['tail_build_seconds'] = float(time.time() - t_tail0)

ev_tail, npos_t, nneg_t, nzero_t = eig_inertia(Tail)
tail_row = {
    'm_range': '%d..inf' % int(NM),
    'min_eig': float(ev_tail[0]), 'max_eig': float(ev_tail[-1]),
    'n_pos': npos_t, 'n_neg': nneg_t, 'n_zero': nzero_t,
    'eigenvalues': [float(e) for e in ev_tail],
}

CONST = mp.zeros(NEB, NEB)
for I in range(NEB):
    for J in range(NEB):
        CONST[I, J] = (-mp.euler - mp.log(mp.pi)) * A0M[I, J]

recon_dev = max(abs(CONST[I, J] + Bsum[I, J] + Tail[I, J] - ARCH[I, J])
                 for I in range(NEB) for J in range(NEB))

data['test1_mode_table_m0_19'] = mode_table
data['test1_tail_m20_inf'] = tail_row
data['test1_A0_max_dev_from_identity'] = float(
    max(abs(A0M[I, J] - (mp.mpf(1) if I == J else mp.mpf(0)))
        for I in range(NEB) for J in range(NEB)))
data['test1_reconstruction_maxdev'] = float(recon_dev)
checks['T1 tower reconstructs ARCH (CONST + sum B_0..19 + tail - ARCH max < 1e-20)'] = bool(
    recon_dev < mp.mpf('1e-20'))

# =====================================================================
# TEST 2 -- inertia bookkeeping (Krein) + eigendirection overlaps
# =====================================================================
M_minus_POLE = mp.zeros(NEB, NEB)
for I in range(NEB):
    for J in range(NEB):
        M_minus_POLE[I, J] = M[I, J] - POLE[I, J]

GAMMA_LOGPI = mp.euler + mp.log(mp.pi)
TOWER_ONLY = mp.zeros(NEB, NEB)
for I in range(NEB):
    for J in range(NEB):
        TOWER_ONLY[I, J] = ARCH[I, J] - PRIMES[I, J] + (GAMMA_LOGPI if I == J else mp.mpf(0))

evM, pM, nM, zM = eig_inertia(M)
evA, pA, nA, zA = eig_inertia(ARCH)
evP, pP, nP, zP = eig_inertia(PRIMES)
evE, pE, nE, zE = eig_inertia(TOWER_ONLY)

Eb_raw, Vb = mp.eigsy(M_minus_POLE)
Eb_list = [mp.mpf(Eb_raw[i]) for i in range(NEB)]
evB = sorted(Eb_list)
pB, nB, zB = inertia_counts(evB)

data['test2_inertia'] = {
    'a_M': {'eigenvalues': [float(e) for e in evM], 'n_pos': pM, 'n_neg': nM, 'n_zero': zM},
    'b_M_minus_POLE': {'eigenvalues': [float(e) for e in evB], 'n_pos': pB, 'n_neg': nB, 'n_zero': zB},
    'c_ARCH': {'eigenvalues': [float(e) for e in evA], 'n_pos': pA, 'n_neg': nA, 'n_zero': zA},
    'd_PRIMES': {'eigenvalues': [float(e) for e in evP], 'n_pos': pP, 'n_neg': nP, 'n_zero': zP},
    'e_tower_only': {'eigenvalues': [float(e) for e in evE], 'n_pos': pE, 'n_neg': nE, 'n_zero': zE},
}
checks['T2a M is PD (bottom > 1e-14)'] = bool(evM[0] > mp.mpf('1e-14'))
checks['T2b inertia of M-POLE recorded'] = True

# c_min = M^{-1} m0 via eigendecomposition, normalized <c, m0> = 1 (script 76's method)
Ef, Vf = mp.eigsy(M)
csol = mp.zeros(NEB, int(1))
for i in range(NEB):
    vi = Vf[:, i]
    pr = sum(vi[r] * m0v[r] for r in range(NEB))
    for r in range(NEB):
        csol[r] += (pr / Ef[i]) * vi[r]
scal = sum(csol[r] * m0v[r] for r in range(NEB))
cmin = [csol[r] / scal for r in range(NEB)]
cmin_norm = mp.sqrt(sum(cmin[r] ** 2 for r in range(NEB)))
m0_norm = mp.sqrt(sum(m0v[r] ** 2 for r in range(NEB)))

all_overlaps = []
neg_overlaps = []
for i in range(NEB):
    vi = Vb[:, i]
    vnorm = mp.sqrt(sum(vi[r] ** 2 for r in range(NEB)))
    ov_m0 = abs(sum(vi[r] * m0v[r] for r in range(NEB))) / (vnorm * m0_norm)
    ov_cmin = abs(sum(vi[r] * cmin[r] for r in range(NEB))) / (vnorm * cmin_norm)
    row = {'index': int(i), 'eigenvalue': float(Eb_list[i]),
           'overlap_with_m0': float(ov_m0), 'overlap_with_cmin': float(ov_cmin),
           'is_negative': bool(Eb_list[i] < -TOL)}
    all_overlaps.append(row)
    if Eb_list[i] < -TOL:
        neg_overlaps.append(row)

data['test2_M_minus_POLE_all_eigendirection_overlaps'] = all_overlaps
data['test2_M_minus_POLE_negative_eigendirection_overlaps'] = neg_overlaps
data['test2_M_minus_POLE_n_negative'] = int(nB)
data['test2_cmin'] = [float(v) for v in cmin]
data['test2_m0'] = [float(m0v[r]) for r in range(NEB)]

outer_m0 = mp.zeros(NEB, NEB)
for I in range(NEB):
    for J in range(NEB):
        outer_m0[I, J] = m0v[I] * m0v[J]
pole_dev = max(abs(POLE[I, J] - 2 * outer_m0[I, J]) for I in range(NEB) for J in range(NEB))
ev_pole, p_pole, n_pole, z_pole = eig_inertia(POLE)
rank_pole = sum(1 for e in ev_pole if abs(e) > mp.mpf('1e-20'))
data['test2_POLE'] = {
    'eigenvalues': [float(e) for e in ev_pole], 'rank': int(rank_pole),
    'max_dev_from_2_outer_m0': float(pole_dev)}
checks['T2 POLE = 2*outer(m0,m0) on even block (max dev < 1e-30)'] = bool(
    pole_dev < mp.mpf('1e-30'))

data['test2_M_minus_POLE_vs_ARCH_minus_PRIMES_maxdev'] = float(
    max(abs(M_minus_POLE[I, J] - (ARCH[I, J] - PRIMES[I, J]))
        for I in range(NEB) for J in range(NEB)))

# =====================================================================
# TEST 3 -- dressed-flow pencil M v = mu K v
# =====================================================================
K = mp.zeros(NEB, NEB)
K2 = mp.zeros(NEB, NEB)
for I, k in enumerate(EVEN):
    ak = a_k(k)
    K[I, I] = ak * ak + mp.mpf(1) / 4
    K2[I, I] = ak * ak

def pencil(Kmat):
    Kinv_sqrt = mp.zeros(NEB, NEB)
    for I in range(NEB):
        Kinv_sqrt[I, I] = 1 / mp.sqrt(Kmat[I, I])
    Msym = Kinv_sqrt * M * Kinv_sqrt
    sym_err = max(abs(Msym[i, j] - Msym[j, i]) for i in range(NEB) for j in range(NEB))
    ev = sorted([mp.mpf(e) for e in mp.eigsy(Msym, eigvals_only=True)])
    ratios = [float(ev[i] / ev[i + 1]) for i in range(len(ev) - 1)]
    return ev, sym_err, ratios

evK, symK, ratK = pencil(K)
evK2, symK2, ratK2 = pencil(K2)

data['test3_K_diag_a2_plus_quarter'] = {
    'mu': [float(e) for e in evK], 'ratios_mu_i_over_mu_ip1': ratK,
    'sym_residual': float(symK)}
data['test3_K2_diag_a2_only'] = {
    'mu': [float(e) for e in evK2], 'ratios_mu_i_over_mu_ip1': ratK2,
    'sym_residual': float(symK2)}
checks['T3 K-pencil computed, symmetric residual < 1e-25 (both K variants)'] = bool(
    symK < mp.mpf('1e-25') and symK2 < mp.mpf('1e-25'))

data['method'] = 'independent nsum per entry (not truncated), dps 30'
data['runtime_seconds'] = float(time.time() - T_START)

# =====================================================================
print("=" * 78)
print(" 92_turok_ps_structure -- host-ghost ledger / Krein inertia / dressed pencil")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print(" full even-sector M eigenvalues (x=5): %s" % ["%.6e" % e for e in evM])
print("-" * 78)
print(" TEST 1 -- per-mode table (m, min_eig, max_eig, n_pos, n_neg, n_zero)")
for row in mode_table:
    print("  m=%2d  min=%+.6e  max=%+.6e  (n_pos=%d n_neg=%d n_zero=%d)" % (
        row['m'], row['min_eig'], row['max_eig'], row['n_pos'], row['n_neg'], row['n_zero']))
print("  tail(%s)  min=%+.6e  max=%+.6e  (n_pos=%d n_neg=%d n_zero=%d)" % (
    tail_row['m_range'], tail_row['min_eig'], tail_row['max_eig'],
    tail_row['n_pos'], tail_row['n_neg'], tail_row['n_zero']))
print("  reconstruction max dev vs ARCH: %.3e" % data['test1_reconstruction_maxdev'])
print("  A0 vs identity max dev: %.3e" % data['test1_A0_max_dev_from_identity'])
print("-" * 78)
print(" TEST 2 -- inertia table (a)-(e)")
for tag, key in [('a M', 'a_M'), ('b M-POLE', 'b_M_minus_POLE'), ('c ARCH', 'c_ARCH'),
                  ('d PRIMES', 'd_PRIMES'), ('e tower-only', 'e_tower_only')]:
    row = data['test2_inertia'][key]
    print("  (%s) n_pos=%d n_neg=%d n_zero=%d  eig=%s" % (
        tag, row['n_pos'], row['n_neg'], row['n_zero'],
        ["%.6e" % e for e in row['eigenvalues']]))
print("  M-POLE ALL eigendirection overlaps (index, eig, |<v,m0>|/|v||m0|, |<v,cmin>|/|v||cmin|, is_neg):")
for r in all_overlaps:
    print("    idx=%d eig=%+.6e  ov_m0=%.6f  ov_cmin=%.6f  neg=%s" % (
        r['index'], r['eigenvalue'], r['overlap_with_m0'], r['overlap_with_cmin'], r['is_negative']))
print("  POLE eigenvalues: %s  rank=%d  dev-from-2-outer-m0=%.3e" % (
    ["%.6e" % e for e in data['test2_POLE']['eigenvalues']],
    data['test2_POLE']['rank'], data['test2_POLE']['max_dev_from_2_outer_m0']))
print("  M-POLE vs ARCH-PRIMES max dev: %.3e" % data['test2_M_minus_POLE_vs_ARCH_minus_PRIMES_maxdev'])
print("-" * 78)
print(" TEST 3 -- dressed pencil mu (M v = mu K v)")
print("  K = diag(a_k^2+1/4):  mu = %s" % ["%.6e" % e for e in data['test3_K_diag_a2_plus_quarter']['mu']])
print("       ratios mu_i/mu_i+1 = %s" % ["%.6f" % r for r in data['test3_K_diag_a2_plus_quarter']['ratios_mu_i_over_mu_ip1']])
print("  K2 = diag(a_k^2):     mu = %s" % ["%.6e" % e for e in data['test3_K2_diag_a2_only']['mu']])
print("       ratios mu_i/mu_i+1 = %s" % ["%.6f" % r for r in data['test3_K2_diag_a2_only']['ratios_mu_i_over_mu_ip1']])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))
print("  runtime: %.1f s (arch build %.1f s, tail build %.1f s)" % (
    data['runtime_seconds'], data['arch_build_seconds'], data['tail_build_seconds']))

with open(os.path.join(OUTDIR, "92_turok_ps_structure.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/92_turok_ps_structure.json")
