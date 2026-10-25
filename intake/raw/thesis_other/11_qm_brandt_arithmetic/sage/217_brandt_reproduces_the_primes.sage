"""Receipt 217: the Brandt matrices reproduce the primes, 2026-09-10.

Two exact structures carried by the same matrices B_n(167), n coprime to 167:
  (i)  ORBIT side  -- tr B_n = sum_s H_167(4n - s^2) + [n square](p-1)/12   (receipt 216)
  (ii) DIVISOR side -- every row of B_n sums to sigma_1(n)
Primality criterion from (ii): n is prime  <=>  sigma_1(n) = n + 1.
Reconstruct pi(x) from the row sums alone and compare with the true prime count.
"""

from sage.all import *
import json, time
from pathlib import Path

t0 = time.time()
res = {}
outp = Path('_out/217_brandt_reproduces_the_primes.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
M = BrandtModule(p)
dim = M.dimension()
NMAX = 100
rows = []
ones = vector(QQ, [1]*dim)

for n in range(1, NMAX+1):
    if gcd(n, p) != 1:
        continue
    Bn = M.hecke_matrix(n).change_ring(QQ)
    rs = Bn*ones
    uniform = bool(len(set(rs)) == 1)
    r0 = ZZ(rs[0])
    rows.append({'n': int(n), 'row_sums_uniform': uniform, 'row_sum': int(r0),
                 'sigma1(n)': int(sigma(n, 1)),
                 'matches_sigma1': bool(r0 == sigma(n, 1)),
                 'is_prime': bool(ZZ(n).is_prime()),
                 'row_sum_equals_n_plus_1': bool(r0 == n+1)})
    if n % 20 == 0:
        print('   ... n=%d  (%.1fs)' % (n, time.time()-t0), flush=True)

rec('A1_all_row_sums_uniform', bool(all(r['row_sums_uniform'] for r in rows)))
rec('A2_row_sum_equals_sigma1_for_all_n', bool(all(r['matches_sigma1'] for r in rows)))
rec('A3_n_tested', int(len(rows)))

# ---- the primality criterion ----
detected = [r['n'] for r in rows if r['row_sum_equals_n_plus_1'] and r['n'] > 1]
true_primes = [n for n in range(2, NMAX+1) if ZZ(n).is_prime() and gcd(n, p) == 1]
rec('B1_detected_primes', [int(x) for x in detected])
rec('B2_true_primes', [int(x) for x in true_primes])
rec('B3_criterion_exact', bool(detected == true_primes))
rec('B4_false_positives', [int(x) for x in detected if not ZZ(x).is_prime()])
rec('B5_false_negatives', [int(x) for x in true_primes if x not in detected])

# ---- pi(x) reconstructed from the row sums alone ----
tab = []
for X in [10, 20, 30, 50, 70, 100]:
    recon = len([n for n in detected if n <= X])
    true  = prime_pi(X)
    tab.append({'x': int(X), 'pi(x) from Brandt row sums': int(recon),
                'true pi(x)': int(true), 'agree': bool(recon == true)})
rec('C1_prime_counting', tab)
rec('C2_pi_reconstruction_exact_to_100', bool(all(t['agree'] for t in tab)))

# ---- and the orbit side at those primes: tr B_q vs the eigenvalue split ----
sp = []
for q in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
    Bq = M.hecke_matrix(q).change_ring(QQ)
    rs = ZZ((Bq*ones)[0])
    cusp = ZZ(CuspForms(Gamma0(p), 2).hecke_matrix(q).trace())
    sp.append({'q': int(q), 'row_sum (Eisenstein eigenvalue)': int(rs),
               'q+1': int(q+1), 'tr B_q': int(Bq.trace()),
               'cuspidal trace': int(cusp),
               'tr = (q+1) + cuspidal': bool(Bq.trace() == (q+1) + cusp)})
rec('D1_eisenstein_carries_the_prime', sp)
rec('D2_split_exact_at_every_prime', bool(all(s['tr = (q+1) + cuspidal'] for s in sp)))
rec('E_elapsed_s', RealField(60)(time.time()-t0).str(digits=5))
