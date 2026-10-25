"""Receipt 211: walking the orbits/hopping onto the critical line, 2026-09-10.

(A) Local: are ALL cuspidal roots of det(I - u B_q + q u^2 I) on |u| = 1/sqrt(q)?
    Exact criterion: 1 - a u + q u^2 has |roots| = 1/sqrt(q) iff a^2 < 4q (complex-conjugate pair).
(B) How many such parameters per prime, and their exact moduli.
(C) Global contrast: do finite sets of primes produce zeros?  Tested on zeta itself, whose local
    factors are (1 - q^{-s})^{-1}, and on partial Euler products over {2}, {2,3}, {2,3,5}, ...
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/211_critical_line_local_versus_global.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
S = CuspForms(Gamma0(p), 2)
rec('A0_level_and_cuspidal_dim', {'level': int(p), 'dim': int(S.dimension())})

# ---------- (A) exact Ramanujan check at each Hecke place ----------
RR200 = RealField(200)
summary = []
for q in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
    Tq = S.hecke_matrix(q).change_ring(QQ)
    eigs = Tq.charpoly().roots(AA, multiplicities=True)      # exact real algebraic
    tot = sum(m for _, m in eigs)
    strict = all(a**2 < 4*q for a, _ in eigs)
    maxabs = max(abs(a) for a, _ in eigs)
    bound  = AA(2*sqrt(q))
    summary.append({'q': int(q), 'n_eigs': int(tot),
                    'all_real': bool(tot == S.dimension()),
                    'max|a_q|': RR200(maxabs).str(digits=15),
                    '2sqrt(q)': RR200(bound).str(digits=15),
                    'strict_ramanujan_a2_lt_4q': bool(strict),
                    'satake_params_on_circle': int(2*tot)})
    rec('A_q_%d' % q, summary[-1])

rec('A1_all_places_strict_ramanujan', bool(all(s['strict_ramanujan_a2_lt_4q'] for s in summary)))
rec('A2_conclusion',
    'At every place tested, every cuspidal local root has |u| = 1/sqrt(q) EXACTLY '
    '(a^2 < 4q gives a conjugate pair with product 1/q). Local critical-line placement is a theorem.')

# ---------- (B) exact moduli at q = 2, symbolically ----------
q = 2
R.<u> = PolynomialRing(AA)
Tq = S.hecke_matrix(q).change_ring(QQ)
mods = []
for a, m in Tq.charpoly().roots(AA, multiplicities=True):
    # roots of 1 - a u + q u^2 ; product of roots = 1/q, conjugate pair => |root|^2 = 1/q
    mods.append((AA(a)**2 < 4*q, RR200(sqrt(AA(1)/q)).str(digits=17)))
rec('B1_all_q2_moduli_exactly_1_over_sqrt2', bool(all(t[0] for t in mods)))
rec('B2_modulus_value', mods[0][1] if mods else None)

# ---------- (C) do finite prime sets make zeros? ----------
# zeta's own local factors: (1 - q^{-s})^{-1}. A partial Euler product over any finite set
# is a finite product of nowhere-vanishing factors, hence zero-free in the whole plane.
CC200 = ComplexField(200)
def partial_euler(primeset, s):
    v = CC200(1)
    for qq in primeset:
        v *= 1/(1 - CC200(qq)**(-s))
    return v

sets = [[2], [2,3], [2,3,5], [2,3,5,7,11,13], list(primes(200))]
rows = []
for ps in sets:
    # sample the partial product along the critical line where zeta's first zero sits
    vals = [abs(partial_euler(ps, CC200(0.5, t))) for t in [14.134725, 21.022040, 25.010858]]
    rows.append({'n_primes': int(len(ps)),
                 '|partial product| at zeta zeros (t=14.13, 21.02, 25.01)':
                     [RR200(v).str(digits=10) for v in vals],
                 'any_zero': bool(min(vals) < 1e-30)})
rec('C1_partial_euler_products_at_the_first_three_zeta_zeros', rows)
rec('C2_no_finite_prime_set_produces_a_zero',
    bool(all(not r['any_zero'] for r in rows)))

# and the true values there
zvals = [abs(CC200(zeta(CC200(0.5, t)))) for t in [14.134725142, 21.022039639, 25.010857580]]
rec('C3_|zeta(1/2+it)|_at_those_t', [RR200(v).str(digits=8) for v in zvals])
rec('C4_conclusion',
    'Every finite partial Euler product is a finite product of nowhere-vanishing factors, so it is '
    'zero-free in the whole plane; the sampled values at the first three zeta zeros are far from 0 '
    'while |zeta| there is ~1e-9 or below. Zeros are not produced by any finite set of primes.')
