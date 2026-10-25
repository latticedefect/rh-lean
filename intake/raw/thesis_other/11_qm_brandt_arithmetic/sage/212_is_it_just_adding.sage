"""Receipt 212: does summing the local data reach the zeros? 2026-09-10.

Question: the local factors are all known exactly, so is the global statement just addition?
Test: Dirichlet partial sums sum_{n<=N} n^{-s} where the series converges (Re s > 1) and where
the zeros live (Re s = 1/2), plus the zero-free bound on the Euler product's half-plane.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/212_is_it_just_adding.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

C = ComplexField(120)
RRp = RealField(120)

def partial(s, N):
    tot = C(0)
    for n in range(1, N+1):
        tot += C(n)**(-s)
    return tot

# ---- (1) where the addition works: Re(s) = 2 ----
s2 = C(2)
z2 = C(zeta(s2))
rows = []
for N in [10, 100, 1000, 10000, 100000]:
    v = partial(s2, N)
    rows.append({'N': int(N), '|partial|': RRp(abs(v)).str(digits=12),
                 '|partial - zeta|': RRp(abs(v - z2)).str(digits=6)})
rec('A1_s_equals_2_converges', rows)
rec('A2_zeta2_target', RRp(abs(z2)).str(digits=12))

# ---- (2) where the zeros live: s = 1/2 + i*14.134725142 ----
t1 = RRp('14.134725141734693790')
s1 = C(RRp(1)/2, t1)
z1 = C(zeta(s1))
rec('B0_zeta_at_first_zero', RRp(abs(z1)).str(digits=8))
rows = []
for N in [10, 100, 1000, 10000, 100000, 1000000]:
    v = partial(s1, N)
    rows.append({'N': int(N), '|partial sum|': RRp(abs(v)).str(digits=10),
                 '|partial - zeta(s)|': RRp(abs(v - z1)).str(digits=10)})
    print('   ... N=%d done' % N, flush=True)
rec('B1_critical_line_partial_sums', rows)

first = RRp(rows[0]['|partial sum|']); last = RRp(rows[-1]['|partial sum|'])
rec('B2_partial_sums_do_not_shrink_toward_zero', bool(last > RRp(1)/10))
rec('B3_ratio_last_over_first', RRp(last/first).str(digits=6))

# ---- (3) the Euler-product half-plane is provably zero-free ----
# For Re(s) = sigma > 1:  |zeta(s)| >= prod_p (1 + p^{-sigma})^{-1} = zeta(2 sigma)/zeta(sigma) > 0
rows = []
for sig in [RRp('1.1'), RRp('1.25'), RRp('1.5'), RRp(2)]:
    lb = RRp(zeta(2*sig)/zeta(sig))
    samples = [abs(C(zeta(C(sig, t)))) for t in [RRp(0), t1, RRp(50), RRp(200)]]
    rows.append({'sigma': sig.str(digits=4),
                 'lower_bound_zeta(2s)/zeta(s)': lb.str(digits=10),
                 'min_|zeta| sampled': RRp(min(samples)).str(digits=10),
                 'bound_respected': bool(min(samples) >= lb)})
rec('C1_zero_free_half_plane_bound', rows)
rec('C2_all_bounds_respected', bool(all(r['bound_respected'] for r in rows)))
rec('C3_conclusion',
    'Adding works on Re(s)>1, where a positive lower bound zeta(2s)/zeta(s) forbids zeros outright. '
    'On the critical line the same addition diverges: partial sums do not approach zeta(s). '
    'The regions where one can add and where the zeros live are disjoint.')
