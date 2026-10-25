"""
87_lattice_xp_spectrum_vs_zeros.sage
The transport statement's decisive lattice test.
  BACKGROUND (ledger 2026-07-02): the symmetric discrete dilation generator on the
  half-lattice is a Jacobi matrix with a_j = (2j+1)/4 ~ j/2; Carleman (sum 1/a_n
  = infinity) => limit point => essentially self-adjoint, deficiency (0,0) --
  the self-adjointness half of (v) is CLASSICAL on this model. What remains is the
  IDENTIFICATION: does the spectrum know the zeros?
  PREDICTION (registered before run): smooth Riemann-von Mangoldt counting matches;
  individual eigenvalue lock to 2*gamma_n unlikely (~20%) for a bare truncation.
  A  operator: A = (x p + p x) with p = (S - S^dag)/(2i) on {1..N}: Hermitian
     tridiagonal, A_{j,j+1} = -(2j+1)/(4i) => real spectrum, symmetric +/- pairs.
     Continuum eigenvalue map: A psi_z = i(2z-1) psi_z => zero z = 1/2 + i*gamma
     <-> |lambda| = 2*gamma.
  B  spectrum: positive eigenvalues lambda_1 < ... for N in {1000, 2000, 4000}
     (convergence check on the low ladder).
  C  compare: lambda_n/2 vs gamma_n (first 30 zeros); and counting function
     N(E) vs smooth N_bar(E) = (E/2pi)(log(E/2pi) - 1) + 7/8 at E = 2*gamma_n.
  D  Weyl/BK check: the truncated xp has its own smooth density ~ (E/2pi) log(N ...);
     report the effective density fit and the honest verdict.
OUTPUT: data only. Date 2026-07-02.
"""
import numpy as np
import mpmath as mp
import json, os

mp.mp.dps = 20

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

ZEROS = [14.134725141734693, 21.022039638771555, 25.010857580145688,
         30.424876125859513, 32.935061587739190, 37.586178158825671,
         40.918719012147495, 43.327073280914999, 48.005150881167159,
         49.773832477672302, 52.970321477714460, 56.446247697063394,
         58.674183890318073, 60.831778524609809, 65.112544048081606,
         67.079810529494173, 69.546401711173979, 72.067157674481907,
         75.704690699083933, 77.144840068874805, 79.337375020249367,
         82.910380854086030, 84.735492980517050, 87.425274613125229,
         88.809111207634465, 92.491899270558484, 94.651344040519848,
         95.870634228245309, 98.831194218193692, 101.317851005731391]

def lattice_xp(N):
    # A_{j,j+1} = -(2j+1)/(4i) = (2j+1) i/4 ; Hermitian
    diag = np.zeros(N)
    off = np.array([(2*j + 1) / 4.0 for j in range(1, N)])
    # eigenvalues of Hermitian tridiagonal with imaginary off-diagonals ==
    # eigenvalues of the REAL antisymmetric-derived symmetric problem:
    # |A| spectrum symmetric; use the real symmetric equivalent:
    # J = tridiag(0, off, 0) real symmetric has SAME |eigenvalues| as A
    # (unitary diagonal gauge e^{i pi j/2} maps i*off -> off).
    from scipy.linalg import eigh_tridiagonal
    w = eigh_tridiagonal(diag, off, eigvals_only=True)
    return np.sort(w)

rows = {}
for N in [1000, 2000, 4000]:
    w = lattice_xp(N)
    pos = w[w > 1e-9]
    rows[int(N)] = [float(x) for x in pos[:40]]
data['positive_eigenvalues_first40'] = rows

# B: low-ladder convergence between N=2000 and N=4000
lo2, lo4 = np.array(rows[2000][:20]), np.array(rows[4000][:20])
conv = float(np.max(np.abs(lo2 - lo4) / lo4))
data['ladder_convergence_2k_vs_4k'] = conv
checks['B  low ladder converged in N (rel change < 5% over doubling)'] = bool(conv < 0.05)

# C: identification test at N=4000
lam = np.array(rows[4000][:30])
gam = np.array(ZEROS[:30])
ratio = lam / (2 * gam)
data['lambda_over_2gamma_first10'] = [float(x) for x in ratio[:10]]
rel_err = np.abs(lam / 2 - gam) / gam
data['rel_err_lambda_half_vs_gamma_first10'] = [float(x) for x in rel_err[:10]]
lock = bool(np.max(rel_err[:10]) < 0.01)
checks['C1 individual lock: lambda_n/2 = gamma_n to 1% (first 10)'] = lock

# smooth counting comparison: N_bar(E) = (E/2pi)(log(E/2pi)-1) + 7/8
def Nbar(E):
    return (E / (2 * np.pi)) * (np.log(E / (2 * np.pi)) - 1) + 7.0 / 8
count_at = [float(np.sum(lam / 2 <= g)) for g in gam[:30]]
nbar_at = [float(Nbar(g)) for g in gam[:30]]
data['counting_lattice_vs_smooth'] = {'lattice_count_at_gamma': count_at[:12],
                                      'smooth_Nbar_at_gamma': nbar_at[:12],
                                      'true_count(n)': list(range(1, 13))}
# does the lattice counting track the smooth zero counting (slope test)?
slope = np.polyfit(nbar_at, count_at, 1)[0]
data['counting_slope_lattice_vs_smooth'] = float(slope)
checks['C2 counting tracks smooth N_bar (slope in [0.5, 2])'] = bool(0.5 < slope < 2.0)

# D: effective density -- fit lambda_n to a*n/log(n+1) style or report spacing
spac = np.diff(lam[:30])
data['mean_spacing_first30'] = float(np.mean(spac))
data['gamma_mean_spacing_first30'] = float(np.mean(np.diff(2 * gam[:30])))

print("=" * 76)
print(" 87_lattice_xp_spectrum_vs_zeros -- the identification test")
print("=" * 76)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 76)
print("  lambda_n/2 (N=4000, first 8): ", ["%.3f" % (x/2) for x in rows[4000][:8]])
print("  gamma_n          (first 8):   ", ["%.3f" % g for g in ZEROS[:8]])
print("  ratio lambda/(2 gamma) first 8:", ["%.3f" % r for r in ratio[:8]])
print("  counting slope (lattice vs smooth):", "%.3f" % data['counting_slope_lattice_vs_smooth'])
print("  mean spacing lattice vs 2gamma:", "%.3f vs %.3f" % (
    data['mean_spacing_first30'], data['gamma_mean_spacing_first30']))
print("-" * 76)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "87_lattice_xp_spectrum_vs_zeros.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/87_lattice_xp_spectrum_vs_zeros.json")
