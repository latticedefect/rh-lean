"""
101_recompute_audit_87_93_97.sage
Independent recomputation of the load-bearing numbers in receipts 87, 93, 97
(and the 92 anatomy they lean on), by DIFFERENT code paths than the originals:
  A (87): dense complex-Hermitian eigensolve (no gauge trick, no tridiagonal
     solver) at N = 1000 vs receipt ladder; fresh tridiagonal runs at
     N in {1000, 2000, 4000} for the spacing-vs-N behavior; lock test vs zeros.
  B (93): t_cusp(n,p) recomputed via CuspForms(Gamma0(p),2).hecke_matrix(n)
     .trace() (modular-symbols pipeline, independent of BrandtModule) on a
     subsample; aggregates (fit_b for n = 4, 9; ratio CVs; sign counts)
     re-derived from the receipt's own raw table.
  C (97): V(0) at three windows from the closed form psi(1/4) = -gamma - 3 ln 2
     - pi/2 (no mpmath psi); negative-set measure and Szego count at x = 5 on an
     independent grid; and the (A-P) even-sector anatomy at x = 5 rebuilt from
     script 100's exact ball machinery (tower archimedean, exact tail): count of
     negative eigenvalues, bottom eigenvalue, pole rank-one eigenvalue, ghost/
     pole-leg alignment -- compared to receipt 92's values.
OUTPUT: data only. Date 2026-07-02.
"""
from sage.all import (RealBallField, ComplexBallField, pi, euler_gamma,
                      prime_powers, primes, Integer, CuspForms, Gamma0)
import mpmath as mp
import numpy as np
import json, os, math, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

def load(name):
    with open(os.path.join(OUTDIR, name)) as f:
        return json.load(f)

R87 = load("87_lattice_xp_spectrum_vs_zeros.json")
R93 = load("93_tower_prime_assembly.json")
R97 = load("97_symbol_well_szego.json")

# ================= A : script 87 =================
ZEROS10 = [14.134725141734693, 21.022039638771555, 25.010857580145688,
           30.424876125859513, 32.935061587739190, 37.586178158825671,
           40.918719012147495, 43.327073280914999, 48.005150881167159,
           49.773832477672302]

def dense_hermitian_spectrum(N):
    A = np.zeros((N, N), dtype=complex)
    for j in range(1, N):
        b = (2 * j + 1) / 4.0
        A[j - 1, j] = 1j * b
        A[j, j - 1] = -1j * b
    return np.sort(np.linalg.eigvalsh(A))

def tridiag_spectrum(N):
    from scipy.linalg import eigh_tridiagonal
    off = np.array([(2 * j + 1) / 4.0 for j in range(1, N)])
    return np.sort(eigh_tridiagonal(np.zeros(N), off, eigvals_only=True))

w_dense = dense_hermitian_spectrum(1000)
pos_dense = w_dense[w_dense > 1e-9][:20]
ref_1000 = np.array(R87['data']['positive_eigenvalues_first40']['1000'][:20])
devA1 = float(np.max(np.abs(pos_dense - ref_1000)))
data['A_dense_vs_receipt_N1000_maxdev'] = devA1
checks['A1 87: dense Hermitian (no gauge) reproduces receipt ladder at N=1000 (< 1e-8)'] = bool(
    devA1 < 1e-8)

spac = {}
for N in [1000, 2000, 4000]:
    w = tridiag_spectrum(N)
    p = w[w > 1e-9][:30]
    spac[int(N)] = float(np.mean(np.diff(p)))
data['A_mean_spacing_first30_by_N'] = spac
checks['A2 87: low-ladder spacing shrinks with N (densification, no discrete limit)'] = bool(
    spac[1000] > spac[2000] > spac[4000])

lam4000 = np.array(tridiag_spectrum(4000))
lam4000 = lam4000[lam4000 > 1e-9][:10]
rel = np.abs(lam4000 / 2 - np.array(ZEROS10)) / np.array(ZEROS10)
data['A_lock_relerr_first10'] = [float(x) for x in rel]
checks['A3 87: no individual lock to gamma_n (max rel err first 10 > 5%)'] = bool(
    float(np.max(rel)) > 0.05)
print("A done (%.0fs)" % (time.time() - T0), flush=True)

# ================= B : script 93 =================
SUB_P = [23, 29, 31, 37, 41, 43]
SUB_N = [2, 4, 9]
mismatch = []
for p in SUB_P:
    S = CuspForms(Gamma0(p), 2)
    for n in SUB_N:
        tr = int(S.hecke_matrix(n).trace())
        ref = int(R93['data']['raw_t_cusp'][str(n)][str(p)])
        if tr != ref:
            mismatch.append({'p': p, 'n': n, 'cuspforms': tr, 'receipt': ref})
data['B_subsample_mismatches'] = mismatch
checks['B1 93: CuspForms(Gamma0(p)) traces match receipt t_cusp on 6x3 subsample (exact)'] = bool(
    len(mismatch) == 0)
print("B1 done (%.0fs)" % (time.time() - T0), flush=True)

raw = R93['data']['raw_t_cusp']
levels = R93['data']['levels']
refit = {}
for n in [4, 9]:
    xs = np.array([float(p) for p in levels])
    ys = np.array([float(raw[str(n)][str(p)]) for p in levels])
    b, a = np.polyfit(xs, ys, 1)
    refit[n] = float(b)
data['B_refit_b'] = {str(n): refit[n] for n in [4, 9]}
data['B_receipt_fit_b'] = {str(n): R93['data']['fit_b'][str(n)] for n in [4, 9]}
checks['B2 93: square-index slopes re-derived from raw match receipt (1e-10) and ~1/12 (15%)'] = bool(
    all(abs(refit[n] - R93['data']['fit_b'][str(n)]) < 1e-10 for n in [4, 9]) and
    all(abs(refit[n] - 1.0 / 12) / (1.0 / 12) < 0.15 for n in [4, 9]))

NVALS = [2, 3, 4, 5, 7, 8, 9]
LAM = {2: math.log(2), 3: math.log(3), 4: math.log(2), 5: math.log(5),
       7: math.log(7), 8: math.log(2), 9: math.log(3)}
avg1 = {n: float(np.mean([float(raw[str(n)][str(p)]) for p in levels])) for n in NVALS}
r1 = [avg1[n] / (LAM[n] / math.sqrt(n)) for n in NVALS]
cv1 = float(np.std(r1) / abs(np.mean(r1)))
data['B_recv_cv_r1'] = cv1
data['B_receipt_cv_r1'] = R93['data']['ratio_cv']['r1_avg1_over_Lambda_sqrt_n']
checks['B3 93: CV of avg1/(Lambda/sqrt n) re-derived matches receipt (1e-9) and is >> 0 (no law)'] = bool(
    abs(cv1 - R93['data']['ratio_cv']['r1_avg1_over_Lambda_sqrt_n']) < 1e-9 and cv1 > 1.0)
sign2 = {'pos': sum(1 for p in levels if raw['2'][str(p)] > 0),
         'neg': sum(1 for p in levels if raw['2'][str(p)] < 0)}
data['B_sign_n2_rederived'] = sign2
data['B_sign_n2_receipt'] = R93['data']['sign_counts']['2']
checks['B4 93: n=2 sign counts re-derived match receipt (sign-mixed, no positive measure)'] = bool(
    sign2['pos'] == R93['data']['sign_counts']['2']['pos'] and
    sign2['neg'] == R93['data']['sign_counts']['2']['neg'] and
    sign2['neg'] > 10)

# ================= C : script 97 (+ 92 anatomy) =================
# C1: V(0) from closed form psi(1/4) = -gamma - 3 ln 2 - pi/2
mp.mp.dps = 25
psi_quarter = -mp.euler - 3 * mp.log(2) - mp.pi / 2
k0 = psi_quarter - mp.log(mp.pi)
v0_indep = {}
for x in [3, 5, 13]:
    L = mp.log(x)
    comb0 = mp.mpf(0)
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2 or mp.log(n) >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        comb0 += 2 * lam / mp.sqrt(n)
    v0_indep[int(x)] = float(k0 - comb0)
ref_v0 = {r['x']: r['V0'] for r in R97['data']['wells']}
devC1 = max(abs(v0_indep[x] - ref_v0[x]) for x in [3, 5, 13])
data['C_V0_indep'] = v0_indep
data['C_V0_receipt'] = {str(x): ref_v0[x] for x in [3, 5, 13]}
checks['C1 97: V(0) via closed-form psi(1/4) matches receipt at x=3,5,13 (< 1e-6)'] = bool(
    devC1 < 1e-6)

# C2: negative-set measure at x = 5, independent grid (no crossing refinement)
mp.mp.dps = 15
def V5(t):
    k = mp.re(mp.psi(0, mp.mpc(0.25, t / 2))) - mp.log(mp.pi)
    c = mp.mpf(0)
    for n in [2, 3, 4]:
        lam = mp.log(2) if n in (2, 4) else mp.log(3)
        c += 2 * lam / mp.sqrt(n) * mp.cos(t * mp.log(n))
    return k - c
NG = 24000
TMAX = 60.0
neg = sum(1 for i in range(NG) if V5(mp.mpf(TMAX) * (i + 0.5) / NG) < 0)
meas_indep = TMAX * neg / NG
szego_indep = float(mp.log(5) * meas_indep / mp.pi)
ref5 = [r for r in R97['data']['wells'] if r['x'] == 5][0]
data['C_szego_x5_indep'] = szego_indep
data['C_szego_x5_receipt'] = ref5['szego_count']
checks['C2 97: independent Szego count at x=5 within 2% of receipt'] = bool(
    abs(szego_indep - ref5['szego_count']) / ref5['szego_count'] < 0.02)
checks['C2b 97: Szego count >> measured n_neg = 1 (the registered negative stands)'] = bool(
    szego_indep > 3.0)
print("C1/C2 done (%.0fs)" % (time.time() - T0), flush=True)

# C3: the 92 anatomy from 100's exact machinery (balls; independent of 92's code)
PREC = 128
RBF = RealBallField(PREC)
CBF = ComplexBallField(PREC)
X = 5
L = RBF(X).log()
EVEN = [1, 3, 5, 7, 9, 11]
NE = len(EVEN)
PI = RBF(pi)
GAMMA = RBF(euler_gamma)

def a_k(k):
    return PI * k / L

def M01(k, c):
    a = a_k(k)
    c = RBF(c)
    return (RBF(2) / L).sqrt() * (-c * L / 2).exp() * a * \
        (1 - RBF(-1) ** k * (c * L).exp()) / (a * a + c * c)

def corr_g(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ss = ai - aj, ai + aj
    ph = aj * t
    def C(w, phase, wz):
        if wz:
            return U * phase.cos()
        return ((w * U + phase).sin() - phase.sin()) / w
    return (1 / L) * (C(d, -ph, i == j) - C(ss, ph, False))

def A_sym(i, j, t):
    return (corr_g(i, j, t) + corr_g(j, i, t)) / 2

def I_sin(s, a):
    z = CBF(-s, a)
    return ((z * CBF(L)).exp() - 1) / z

def I_ucos(s, a):
    z = CBF(-s, a)
    zL = z * CBF(L)
    return (zL.exp() * (zL - 1) + 1) / (z * z)

def LA(i, j, s):
    ai, aj = a_k(i), a_k(j)
    if i == j:
        z = CBF(-s, ai)
        Jcos = (((z * CBF(L)).exp() - 1) / z).real()
        Ku = I_ucos(s, ai).real()
        Isn = I_sin(s, ai).imag()
        return (1 / L) * (L * Jcos - Ku + Isn / ai)
    d, ss = ai - aj, ai + aj
    ci = (1 / L) * (1 / ss - 1 / d)
    cj = (1 / L) * (1 / d + 1 / ss)
    return ci * I_sin(s, ai).imag() + cj * I_sin(s, aj).imag()

def tail_exact(i, j, M):
    Mb = RBF(M)
    smin = 2 * Mb + RBF(1) / 2
    ai, aj = a_k(i), a_k(j)
    def geo_bound(coefabs):
        C = coefabs * (L * smin + 2) / (smin * smin)
        return C * (-smin * L).exp() / (1 - (-2 * L).exp())
    if i == j:
        a = ai
        alpha = CBF(RBF(1) / 4, a / 2)
        psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
        psi1 = RBF(Mb + 1).psi()
        z2A = CBF(2).zeta(CBF(Mb) + alpha)
        rat = (psiA.real() - psi1) + z2A.real() / (2 * L) - psiA.imag() / (L * a)
        gb = geo_bound(2 * (1 / L) * (L + 1 + 1 / a) * (1 + smin * L))
    else:
        d, ss = ai - aj, ai + aj
        ci = (1 / L) * (1 / ss - 1 / d)
        cj = (1 / L) * (1 / d + 1 / ss)
        rat = RBF(0)
        for (c, a) in [(ci, ai), (cj, aj)]:
            alpha = CBF(RBF(1) / 4, a / 2)
            psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
            rat += -2 * c * (psiA.imag() / 2)
        gb = geo_bound(2 * (abs(ci) + abs(cj)))
    return rat.add_error(gb.upper())

def arch_tower(i, j, M=48):
    A0 = A_sym(i, j, RBF(0))
    acc = (-GAMMA - PI.log()) * A0
    for m in range(M):
        s = RBF(2 * m) + RBF(1) / 2
        acc += A0 / (m + 1) - 2 * LA(i, j, s)
    acc += tail_exact(i, j, M)
    return acc

AP = [[RBF(0)] * NE for _ in range(NE)]
for n in [2, 3, 4]:
    ln = RBF(n).log()
    lam = RBF(2 if n in (2, 4) else 3).log()
    wgt = 2 * lam / RBF(n).sqrt()
    for I, ki in enumerate(EVEN):
        for J, kj in enumerate(EVEN):
            if J >= I:
                c = A_sym(ki, kj, ln)
                AP[I][J] -= wgt * c
                if I != J:
                    AP[J][I] -= wgt * c
for I, ki in enumerate(EVEN):
    for J, kj in enumerate(EVEN):
        if J >= I:
            v = arch_tower(ki, kj)
            AP[I][J] += v
            if I != J:
                AP[J][I] += v

APc = np.array([[float(AP[I][J].mid()) for J in range(NE)] for I in range(NE)])
wAP, VAP = np.linalg.eigh(APc)
n_neg = int(np.sum(wAP < 0))
lam_neg = float(wAP[0])
m0 = np.array([float(M01(k, RBF(-1) / 2).mid() + M01(k, RBF(1) / 2).mid()) * 0 for k in EVEN])
# pole vector: entry pattern M0_i M1_j + M1_i M0_j = m u^T + u m^T with u = M1, m = M0;
# 92's rank-one form: POLE = 2 m0 m0^T with m0 built so that this holds on the even sector
# where M1 = M0-symmetric; verify rank and eigenvalue directly instead:
POLE = np.zeros((NE, NE))
M0v = np.array([float(M01(k, RBF(-1) / 2).mid()) for k in EVEN])
M1v = np.array([float(M01(k, RBF(1) / 2).mid()) for k in EVEN])
for I in range(NE):
    for J in range(NE):
        POLE[I, J] = M0v[I] * M1v[J] + M1v[I] * M0v[J]
wP = np.linalg.eigvalsh(POLE)
pole_top = float(wP[-1])
rank_pole = int(np.sum(np.abs(wP) > 1e-12 * np.max(np.abs(wP))))
ghost = VAP[:, 0]
mdir = (M0v + M1v)
align = float(abs(np.dot(ghost, mdir)) / (np.linalg.norm(ghost) * np.linalg.norm(mdir)))
data['C3_AP_eigs'] = [float(x) for x in wAP]
data['C3_n_neg'] = n_neg
data['C3_lambda_neg'] = lam_neg
data['C3_pole_eigs'] = [float(x) for x in wP]
data['C3_pole_rank_numeric'] = rank_pole
data['C3_ghost_pole_alignment'] = align
data['C3_receipt_92'] = {'lambda_neg': -3.24119, 'pole_eig': 3.27134,
                         'alignment': 0.99868, 'n_neg': 1}
checks['C3 92: A-P has EXACTLY ONE negative direction (rebuilt from exact machinery)'] = bool(
    n_neg == 1)
checks['C4 92: lambda_neg and pole eigenvalue match receipt 92 (1e-3)'] = bool(
    abs(lam_neg - (-3.24119)) < 1e-3 and abs(pole_top - 3.27134) < 1e-3)
checks['C5 92: ghost aligned with pole direction (> 0.99)'] = bool(align > 0.99)

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 101_recompute_audit_87_93_97 -- independent recomputation of the receipts")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  A spacing by N:", data['A_mean_spacing_first30_by_N'])
print("  B refit b4/b9: %.6f / %.6f  (1/12 = %.6f)" % (refit[4], refit[9], 1.0 / 12))
print("  B CV(r1) re-derived: %.4f (receipt %.4f)" % (cv1, data['B_receipt_cv_r1']))
print("  C V(0) indep:", v0_indep)
print("  C szego x5: %.3f (receipt %.3f)" % (szego_indep, ref5['szego_count']))
print("  C3 A-P eigs:", ["%.4f" % x for x in wAP])
print("  C3 pole eigs:", ["%.4f" % x for x in wP])
print("  C3 alignment: %.5f" % align)
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "101_recompute_audit_87_93_97.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/101_recompute_audit_87_93_97.json")
