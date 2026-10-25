"""
93_tower_prime_assembly.sage
Coefficient-level test of the level tower against the truncated Weil form's
prime coefficients c_n = Lambda(n)/sqrt(n) (von Mangoldt over square root).
The framework's level tower is the family of Brandt modules B(p) (weight 2,
dimension = class number H(p)) at prime levels p. For each level p and each
n in {2,3,4,5,7,8,9} (n coprime to p): T = B(p).hecke_matrix(n), tr_full =
trace(T), the Eisenstein eigenvalue sigma_1(n) is verified against the row
sums of T, and t_cusp(n,p) = tr_full - sigma_1(n) is the trace of T_n on the
cuspidal subspace S_2(Gamma_0(p)). This includes the prime-power
discriminating cases n = 4, 8 (Lambda = log 2) and n = 9 (Lambda = log 3),
where Lambda(n) departs from a simple "is n prime" indicator.
Averaged over the tower (raw mean avg1_n, and per-eigenform mean avg2_n =
average of t_cusp/dim_cusp), t_cusp(n,p) is tested against four candidate
closed forms of n: Lambda(n)/sqrt(n), Lambda(n), n*Lambda(n), and the
Eichler-Selberg hyperbolic-term function sum_{d|n} min(d,n/d). The ratio
avg1_n / (candidate law evaluated at n) is recorded for each n; the law
whose ratio vector has coefficient of variation (std/|mean| across n) near
0 is the one with a level-independent, n-independent proportionality
constant -- the signature of avg1_n being (proportional to) that law. A
least-squares fit t_cusp(n,p) = a_n + b_n*p over the tower is also recorded,
plus sign counts of t_cusp(n,p) over p (the positivity-of-weights question).
Levels: all primes 23 <= p <= 400 (same range as script 72), 70 levels.
OUTPUT: data only. Date 2026-07-02.
"""
from sage.all import *
import numpy as np
import json, os, math

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}

P_MIN, P_MAX = 23, 400
NVALS = [2, 3, 4, 5, 7, 8, 9]
LAMBDA = {2: math.log(2), 3: math.log(3), 4: math.log(2), 5: math.log(5),
          7: math.log(7), 8: math.log(2), 9: math.log(3)}


def divisor_min_sum(n):
    return int(sum(min(d, n // d) for d in divisors(n)))


DIVSUM = {n: divisor_min_sum(n) for n in NVALS}

levels_all = [int(x) for x in primes(P_MIN, P_MAX + 1)]

# ---------------- per-level Hecke data ----------------
dim_by_p = {}
dim_cusp_by_p = {}
t_cusp = {n: {} for n in NVALS}
row_sum_checks = {n: {} for n in NVALS}
row_sums_actual = {n: {} for n in NVALS}
weighted_checks = {n: {} for n in NVALS}
skipped = []

row_sum_all_pass = True
row_sum_any_run = False

for p in levels_all:
    try:
        B = BrandtModule(p)
        dim = int(B.dimension())
        w = [Integer(x) for x in B.monodromy_weights()]
    except Exception as e:
        skipped.append({'p': int(p), 'reason': str(e)})
        continue
    dim_by_p[p] = dim
    dim_cusp_by_p[p] = int(dim - 1)
    winv = None
    for n in NVALS:
        if gcd(n, p) != 1:
            skipped.append({'p': int(p), 'n': int(n), 'reason': 'gcd(n,p) != 1'})
            continue
        T = B.hecke_matrix(n)
        tr_full = int(T.trace())
        eisen = int(sigma(n, 1))
        nrows_check = min(3, dim)
        rsums = [int(sum(T.row(i))) for i in range(nrows_check)]
        rs_ok = all(r == eisen for r in rsums)
        row_sum_any_run = True
        if not rs_ok:
            row_sum_all_pass = False
        wcheck = None
        if not rs_ok:
            if winv is None:
                winv = vector(QQ, [1 / wi for wi in w])
            Tw = T * winv
            wcheck = bool(all(Tw[i] == eisen * winv[i] for i in range(dim)))
        t_cusp[n][p] = tr_full - eisen
        row_sum_checks[n][p] = bool(rs_ok)
        row_sums_actual[n][p] = rsums
        weighted_checks[n][p] = wcheck

levels_used = sorted(dim_by_p.keys())

data['levels'] = levels_used
data['n_levels'] = len(levels_used)
data['n_values'] = [int(n) for n in NVALS]
data['lambda'] = {str(n): LAMBDA[n] for n in NVALS}
data['divisor_min_sum'] = {str(n): DIVSUM[n] for n in NVALS}
data['dim'] = {str(p): dim_by_p[p] for p in levels_used}
data['dim_cusp'] = {str(p): dim_cusp_by_p[p] for p in levels_used}
data['dim_cusp_zero_levels'] = [int(p) for p in levels_used if dim_cusp_by_p[p] == 0]
data['skipped'] = skipped

data['raw_t_cusp'] = {str(n): {str(p): t_cusp[n][p] for p in levels_used} for n in NVALS}
data['row_sum_checks'] = {str(n): {str(p): row_sum_checks[n][p] for p in levels_used} for n in NVALS}
data['row_sums_actual'] = {str(n): {str(p): row_sums_actual[n][p] for p in levels_used} for n in NVALS}
data['weighted_eig_checks'] = {str(n): {str(p): weighted_checks[n][p] for p in levels_used} for n in NVALS}

# ---------------- averages, fit, signs ----------------
avg1, avg2, fit_a, fit_b, sign_counts = {}, {}, {}, {}, {}
for n in NVALS:
    vals = [t_cusp[n][p] for p in levels_used]
    avg1[n] = float(sum(vals)) / len(vals)
    vals2 = [float(t_cusp[n][p]) / dim_cusp_by_p[p] for p in levels_used if dim_cusp_by_p[p] != 0]
    avg2[n] = float(sum(vals2)) / len(vals2) if vals2 else None
    xs = np.array([float(p) for p in levels_used])
    ys = np.array([float(v) for v in vals])
    b_n, a_n = np.polyfit(xs, ys, 1)
    fit_a[n] = float(a_n)
    fit_b[n] = float(b_n)
    pos = int(sum(1 for v in vals if v > 0))
    neg = int(sum(1 for v in vals if v < 0))
    zero = int(sum(1 for v in vals if v == 0))
    sign_counts[n] = {'pos': pos, 'neg': neg, 'zero': zero}

data['avg1'] = {str(n): avg1[n] for n in NVALS}
data['avg2'] = {str(n): avg2[n] for n in NVALS}
data['fit_a'] = {str(n): fit_a[n] for n in NVALS}
data['fit_b'] = {str(n): fit_b[n] for n in NVALS}
data['sign_counts'] = {str(n): sign_counts[n] for n in NVALS}

# ---------------- ratio tables against four candidate laws ----------------


def cv(vals):
    arr = np.array(vals, dtype=float)
    mean = arr.mean()
    std = arr.std()
    if mean == 0:
        return None
    return float(std / abs(mean))


r1 = {n: avg1[n] / (LAMBDA[n] / math.sqrt(n)) for n in NVALS}
r2 = {n: avg1[n] / LAMBDA[n] for n in NVALS}
r3 = {n: avg1[n] / (n * LAMBDA[n]) for n in NVALS}
r4 = {n: avg1[n] / DIVSUM[n] for n in NVALS}

cv1, cv2, cv3, cv4 = (cv(list(r1.values())), cv(list(r2.values())),
                      cv(list(r3.values())), cv(list(r4.values())))

data['ratios'] = {
    'r1_avg1_over_Lambda_sqrt_n': {str(n): r1[n] for n in NVALS},
    'r2_avg1_over_Lambda': {str(n): r2[n] for n in NVALS},
    'r3_avg1_over_n_Lambda': {str(n): r3[n] for n in NVALS},
    'r4_avg1_over_divisor_min_sum': {str(n): r4[n] for n in NVALS},
}
data['ratio_cv'] = {
    'r1_avg1_over_Lambda_sqrt_n': cv1,
    'r2_avg1_over_Lambda': cv2,
    'r3_avg1_over_n_Lambda': cv3,
    'r4_avg1_over_divisor_min_sum': cv4,
}

# ---------------- checks ----------------
checks['levels computed >= 60'] = bool(len(levels_used) >= 60)
checks['Eisenstein row-sum sigma_1(n) verified at all levels tested'] = bool(
    row_sum_all_pass and row_sum_any_run)
checks['raw tables saved'] = bool(
    all(len(data['raw_t_cusp'][str(n)]) == len(levels_used) for n in NVALS))

# ---------------- report ----------------
print("=" * 78)
print(" 93_tower_prime_assembly -- level tower vs Lambda(n)/sqrt(n)")
print("=" * 78)
print("  levels: primes %d..%d -> %d levels used (%d skipped)" % (
    P_MIN, P_MAX, len(levels_used), len(skipped)))
print("-" * 78)
print("  %-3s %14s %14s %10s %10s %8s %8s" % (
    "n", "avg1_n", "avg2_n", "fit_a_n", "fit_b_n", "Lambda", "divsum"))
for n in NVALS:
    print("  %-3d %14.6f %14.6f %10.6f %10.6f %8.4f %8d" % (
        n, avg1[n], avg2[n] if avg2[n] is not None else float('nan'),
        fit_a[n], fit_b[n], LAMBDA[n], DIVSUM[n]))
print("-" * 78)
print("  %-3s %14s %14s %14s %14s" % ("n", "r1(La/sqn)", "r2(Lambda)", "r3(n*La)", "r4(divsum)"))
for n in NVALS:
    print("  %-3d %14.6f %14.6f %14.6f %14.6f" % (n, r1[n], r2[n], r3[n], r4[n]))
print("  CV (std/|mean| over n):  r1=%s  r2=%s  r3=%s  r4=%s" % (
    ("%.6f" % cv1) if cv1 is not None else "None",
    ("%.6f" % cv2) if cv2 is not None else "None",
    ("%.6f" % cv3) if cv3 is not None else "None",
    ("%.6f" % cv4) if cv4 is not None else "None"))
print("-" * 78)
print("  sign counts (pos/neg/zero) of t_cusp(n,p) over %d levels:" % len(levels_used))
for n in NVALS:
    sc = sign_counts[n]
    print("    n=%d: pos=%d neg=%d zero=%d" % (n, sc['pos'], sc['neg'], sc['zero']))
print("-" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "93_tower_prime_assembly.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/93_tower_prime_assembly.json")
