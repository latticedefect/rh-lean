"""Receipt 209: the Brandt curvature trace and the prime-orbit sum are one object, 2026-09-10.

Left side  (local/curvature): (B^2)_vv is the local walk count, its deviation the discrete
curvature (Ch11 sec 11.6.7); its trace is the a_2-type integral.
Right side (orbit/hopping):   1/det(I-uB) = prod_d (1-u^d)^(-pi_d), tr(B^k) = sum_{d|k} d pi_d.
Bridge tested here: -log det(I - uB) = sum_k tr(B^k) u^k / k, so the generating function of the
curvature traces IS the orbit-counting zeta, with hopping u conjugate to walk length k.
Also separates the two walk families: tr(B^k) (directed, with backtracking) versus the
non-backtracking N_Bk quoted as heat-kernel coefficients in Ch11 sec 11.6.8c.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/209_curvature_trace_equals_orbit_sum.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
n = B.nrows()
rec('A0_level', int(p))
rec('A1_dimension_H', int(n))
rec('A2_row_sums', sorted(set(int(s) for s in B*vector([1]*n))))

# ---- local side: (B^2)_vv and its deviation ----
B2 = B*B
loc = [int(B2[i, i]) for i in range(n)]
rec('B1_local_walk_counts_B2_vv', sorted(set(loc)))
rec('B2_local_multiset', {str(v): int(loc.count(v)) for v in sorted(set(loc))})
mean = QQ(sum(loc))/n
rec('B3_mean_local_count', str(mean))
rec('B4_deviations', sorted(set(str(QQ(v) - mean) for v in loc)))
rec('B5_trace_B2_equals_sum_of_local', bool(sum(loc) == B2.trace()))

# ---- traces ----
K = 12
tr = [int((B**k).trace()) for k in range(1, K+1)]
rec('C1_trace_B_k', tr)

# ---- orbit side: pi_d from the Euler product, by Moebius inversion on the traces ----
pi = {}
for d in range(1, K+1):
    s = sum(moebius(d//e) * tr[e-1] for e in divisors(d))
    assert s % d == 0, (d, s)
    pi[d] = int(s//d)
rec('D1_prime_orbit_counts_pi_d', [pi[d] for d in range(1, K+1)])
rec('D2_pi_d_all_nonnegative_integers', bool(all(pi[d] >= 0 for d in pi)))
rec('D3_matches_chapter_values',
    bool([pi[d] for d in range(1, 13)] ==
         [4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881]))

# ---- the identity tr(B^k) = sum_{d|k} d pi_d ----
ok = all(tr[k-1] == sum(d*pi[d] for d in divisors(k)) for k in range(1, K+1))
rec('D4_trace_equals_orbit_sum_all_k', bool(ok))
rec('D5_worked_k2', {'tr_B2': int(tr[1]), 'pi_1_plus_2pi_2': int(pi[1] + 2*pi[2])})

# ---- the bridge: -log det(I - uB) = sum_k tr(B^k) u^k / k ----
R.<u> = PowerSeriesRing(QQ, default_prec=K+1)
detser = (identity_matrix(QQ, n) - u*B.change_ring(QQ)).det()
lhs = -log(R(detser) + O(u**(K+1)))
rhs = sum(QQ(tr[k-1])/k * u**k for k in range(1, K+1)) + O(u**(K+1))
rec('E1_log_det_equals_trace_generating_function', bool(lhs == rhs))

# ---- and the Euler product form itself ----
prod = R(1)
for d in range(1, K+1):
    prod *= (1 - u**d)**(-pi[d])
rec('E2_euler_product_equals_inverse_det',
    bool((prod - R(1)/R(detser) + O(u**(K+1))).is_zero()))

# ---- the curvature family: Ihara/Hashimoto non-backtracking recursion on B ----
# p_0 = I, p_1 = B, p_k = B p_{k-1} - q p_{k-2} with q = 2 (the graph is (q+1)=3-regular)
q = 2
P = [identity_matrix(ZZ, n), B]
for k in range(2, 9):
    P.append(B*P[k-1] - q*P[k-2])
NB = [int(P[k].trace()) for k in range(0, 9)]
rec('F1_ihara_nonbacktracking_traces_p_k', NB)
rec('F2_a0_a2_a4_a6', {'a0': NB[0], 'a2': NB[2], 'a4': NB[4], 'a6': NB[6]})
rec('F3_matches_chapter_11_6_8c',
    bool(NB[0] == 15 and NB[2] == 20 and NB[4] == 38 and NB[6] == 144))
rec('F4_a6_is_ZA_squared', bool(NB[6] == 12**2))
rec('F5_a2_is_sigma1_times_S', bool(NB[2] == 4*5))

# explicit: each a_{2n} is an integer combination of the tr(B^k) already computed
rec('F6_a2_from_traces',  {'expr': 'tr(B^2) - 2*dim', 'value': int(tr[1] - 2*n), 'equals_a2': bool(tr[1] - 2*n == NB[2])})
rec('F7_a4_from_traces',  {'expr': 'tr(B^4) - 6*tr(B^2) + 4*dim',
                           'value': int(tr[3] - 6*tr[1] + 4*n), 'equals_a4': bool(tr[3] - 6*tr[1] + 4*n == NB[4])})
rec('F8_a6_from_traces',  {'expr': 'tr(B^6) - 10*tr(B^4) + 24*tr(B^2) - 8*dim',
                           'value': int(tr[5] - 10*tr[3] + 24*tr[1] - 8*n),
                           'equals_a6': bool(tr[5] - 10*tr[3] + 24*tr[1] - 8*n == NB[6])})
rec('F9_summary',
    'tr(B^k) -> Ihara recursion -> a_{2n} (Seeley-DeWitt / Einstein-Hilbert, Ch11 11.6.8c); '
    'tr(B^k) -> Moebius inversion -> pi_d (prime orbits, Ch5 5.5.5); '
    'both are transforms of the one sequence tr(B^k), whose generating function is -log det(I-uB).')
