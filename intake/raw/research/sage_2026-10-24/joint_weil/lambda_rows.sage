# lambda_rows.sage  --  step 1 of the joint Weil test (2026-10-24)
# Von Mangoldt coefficients of the three Brandt rows on their windows, exact.
#   a_r(n) = G_r(n)/6 (rows_<p>.npz, key G[r,r,n]); Lambda_a = (a*log) * a^{-1}
#   stored exactly as Q-linear combinations of log p.
# Checks: row eta vs direct Lambda of L(eta) = zeta_{Q(2^(1/3))}/zeta (prime splitting in Q(2^(1/3)));
#         row 0 vs Lambda_{zeta_K} + Lambda_P + Lambda_R, K = Q(sqrt -3), P = 1+2*4^-s, R = 1-3^-s+3*9^-s.
#   Also: the cell-trace sequence c(n) = sum_r G_r(n)/18 (= tr over the CM cells of M(n), normalised) and its Lambda.
# Usage: sage lambda_rows.sage <p> [nmax]      (nmax default 3*window)
import sys, json, os
import numpy as np
from collections import defaultdict

p = int(sys.argv[1])
HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if len(sys.argv[0]) > 0 else os.getcwd()
ROWS = os.path.join(HERE, '..', 'brandt_rows', 'rows_%d.npz' % p)
d = np.load(ROWS)
N = int(d['window']); NMAX = int(d['NMAX'])
nmax = int(sys.argv[2]) if len(sys.argv) > 2 else min(NMAX, 3 * N)
G = d['G']

def exact_int(z):
    zr = complex(z)
    r = int(round(zr.real))
    assert abs(zr.real - r) == 0 and abs(zr.imag) == 0, (z,)
    return r

rows = {}
for r in range(3):
    rows[r] = [QQ(0)] + [QQ(exact_int(G[r, r, n])) / 6 for n in range(1, nmax + 1)]
rows['c'] = [QQ(0)] + [QQ(sum(exact_int(G[r, r, n]) for r in range(3))) / 18 for n in range(1, nmax + 1)]
for key in rows:
    assert rows[key][1] == 1

def dirichlet_inverse(a, M):
    b = [QQ(0)] * (M + 1); b[1] = QQ(1) / a[1]
    for n in range(2, M + 1):
        s = QQ(0)
        for dd in divisors(n):
            if dd > 1:
                s += a[dd] * b[n // dd]
        b[n] = -s / a[1]
    return b

def logvec(n):
    return {int(q): QQ(e) for q, e in factor(n)} if n > 1 else {}

def vonmangoldt_of(a, M):
    """Lambda_a(n) = sum_{d|n} a(d) log d * a^{-1}(n/d), as dict prime -> rational coefficient of log prime."""
    b = dirichlet_inverse(a, M)
    out = [dict() for _ in range(M + 1)]
    for n in range(2, M + 1):
        acc = defaultdict(lambda: QQ(0))
        for dd in divisors(n):
            if dd == 1 or a[dd] == 0 or b[n // dd] == 0:
                continue
            for q, e in logvec(dd).items():
                acc[q] += a[dd] * e * b[n // dd]
        out[n] = {q: v for q, v in acc.items() if v != 0}
    return out

# --- direct Lambda's -------------------------------------------------------
R.<x> = QQ[]
F.<b> = NumberField(x^3 - 2)
def lam_eta_direct(M):
    out = [dict() for _ in range(M + 1)]
    for q in prime_range(2, M + 1):
        fs = [P.residue_class_degree() for P in F.primes_above(q)]
        m = 1
        while q^m <= M:
            c = sum(f for f in fs if m % f == 0) - 1      # Lambda_F - Lambda_zeta, in units of log q
            if c != 0:
                out[q^m] = {int(q): QQ(c)}
            m += 1
    return out

def series_coeffs(num, den, M):
    """power series coefficients of num(u)/den(u) up to u^M."""
    S.<u> = PowerSeriesRing(QQ, default_prec=M + 2)
    return list((num(u) / den(u)).padded_list(M + 1))

def lam_0_direct(M):
    out = [defaultdict(lambda: QQ(0)) for _ in range(M + 1)]
    for q in prime_range(2, M + 1):
        chi = kronecker_symbol(-3, q)
        m = 1
        while q^m <= M:
            out[q^m][int(q)] += 1 + chi^m          # Lambda_{zeta_K}(q^m) = (1 + chi(q)^m) log q
            m += 1
    T.<u> = QQ[]
    # -P'/P = log4 * 2u/(1+2u), u = 4^-s ; coefficient of log 2 is 2*(...)
    cP = series_coeffs(2 * u, 1 + 2 * u, 40)
    j = 1
    while 4^j <= M:
        out[4^j][2] += 2 * cP[j]; j += 1
    # -R'/R = log3 * u(-1+6u)/(1-u+3u^2), u = 3^-s
    cR = series_coeffs(u * (-1 + 6 * u), 1 - u + 3 * u^2, 40)
    j = 1
    while 3^j <= M:
        out[3^j][3] += cR[j]; j += 1
    return [{q: v for q, v in dd.items() if v != 0} for dd in out]

def eq(u, v):
    return {k: w for k, w in u.items() if w != 0} == {k: w for k, w in v.items() if w != 0}

def first_mismatch(A, B, M):
    for n in range(2, M + 1):
        if not eq(A[n], B[n]):
            return n
    return None

def first_non_primepower(A, M):
    for n in range(2, M + 1):
        if A[n] and not (len(factor(n)) == 1 and set(A[n].keys()) == {int(factor(n)[0][0])}):
            return n
    return None

def tofloat(dv):
    return float(sum(v * log(RR(q)) for q, v in dv.items())) if dv else 0.0

lam = {k: vonmangoldt_of(rows[k], nmax) for k in rows}
lam_eta = lam_eta_direct(nmax)
lam_0 = lam_0_direct(nmax)

res = {'p': p, 'N': N, 'nmax': nmax}
res['eta_row_vs_direct_first_mismatch'] = first_mismatch(lam[1], lam_eta, nmax)
res['etabar_row_vs_direct_first_mismatch'] = first_mismatch(lam[2], lam_eta, nmax)
res['triv_row_vs_direct_first_mismatch'] = first_mismatch(lam[0], lam_0, nmax)
res['eta_row_first_non_primepower_support'] = first_non_primepower(lam[1], nmax)
res['triv_row_first_non_primepower_support'] = first_non_primepower(lam[0], nmax)
res['celltrace_first_non_primepower_support'] = first_non_primepower(lam['c'], nmax)
# window agreement statements (n < N is what the window comb uses)
res['eta_agree_on_window'] = all(eq(lam[1][n], lam_eta[n]) for n in range(2, N))
res['triv_agree_on_window'] = all(eq(lam[0][n], lam_0[n]) for n in range(2, N))
res['etabar_equals_eta_on_window'] = all(eq(lam[1][n], lam[2][n]) for n in range(2, N))
# sum-of-rows Lambda (= Lambda of the product Z_0 L(eta)^2) vs Lambda of the cell trace
res['sum_rows_vs_celltrace_first_mismatch'] = first_mismatch(
    [{q: lam[0][n].get(q, 0) + lam[1][n].get(q, 0) + lam[2][n].get(q, 0) for q in set(lam[0][n]) | set(lam[1][n]) | set(lam[2][n])} for n in range(nmax + 1)],
    lam['c'], nmax)
out = {'meta': res,
       'window_lambda_float': {str(k): [tofloat(lam[k][n]) for n in range(N)] for k in [0, 1, 2, 'c']},
       'window_lambda_exact': {str(k): {str(n): {str(q): str(v) for q, v in lam[k][n].items()} for n in range(2, N) if lam[k][n]} for k in [0, 1, 2, 'c']},
       'direct_eta_float_to_nmax': [tofloat(lam_eta[n]) for n in range(nmax + 1)],
       'direct_0_float_to_nmax': [tofloat(lam_0[n]) for n in range(nmax + 1)]}
for k, v in res.items():
    print('%-45s %s' % (k, v))
# a few exact values for the log
for n in [2, 3, 4, 7, 8, 9, 12, 13, 16, 27, 31, 43]:
    if n < N:
        print('n=%3d  eta:%s  triv:%s  cell:%s' % (n, lam[1][n], lam[0][n], lam['c'][n]))
json.dump(out, open(os.path.join(HERE, 'lambda_%d.json' % p), 'w'), indent=1, default=lambda o: int(o) if o in ZZ else str(o))
print('saved lambda_%d.json' % p)
