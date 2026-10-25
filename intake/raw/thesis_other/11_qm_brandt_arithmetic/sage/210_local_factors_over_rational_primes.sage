"""Receipt 210: the two prime distributions at level 167, 2026-09-10.

(A) fixed Hecke place q=2, varying walk length d: prime flip-orbits pi_d.  Graph/Ihara zeta.
(B) fixed level 167, varying rational prime q: det(I - u B_q + q u^2 I) as the inverse local
    factor at q of zeta(s) zeta(s-1) prod_f L(f,s).
Only (B) is indexed by rational primes.  This receipt tests (B) directly.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/210_local_factors_over_rational_primes.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
M = BrandtModule(p)
R.<u> = PolynomialRing(QQ)
S = CuspForms(Gamma0(p), 2)
rec('A1_level', int(p))
rec('A2_brandt_dim', int(M.dimension()))
rec('A3_genus_dim_S2', int(S.dimension()))

for q in [2, 3, 5, 7, 11, 13]:
    Bq = M.hecke_matrix(q).change_ring(QQ)
    n = Bq.nrows()
    lhs = (identity_matrix(QQ, n) - u*Bq + q*u**2*identity_matrix(QQ, n)).det()

    # cuspidal Hecke eigenvalues at q: charpoly of T_q on S_2(Gamma0(167))
    Tq = S.hecke_matrix(q).change_ring(QQ)
    cp_cusp = Tq.charpoly()
    # build prod_f (1 - a u + q u^2) over the 14 cuspidal eigenvalues via the reversed charpoly
    # prod (1 - a_i u + q u^2) = prod ( q u^2 (1/u ... ) ) -> use resultant-free construction:
    d = cp_cusp.degree()
    x = cp_cusp.parent().gen()
    # substitute a -> (1 + q u^2)/u  and clear denominators:  prod (1 - a u + qu^2) = u^d * cp(( 1+qu^2)/u )
    cusp_local = R(u**d * cp_cusp.subs({x: (1 + q*u**2)/u}))
    eis_local  = (1 - u)*(1 - q*u)
    rhs = eis_local * cusp_local

    ok = bool((lhs - rhs).is_zero())
    rec('B_local_factor_q_%d' % q,
        {'degree_lhs': int(lhs.degree()), 'degree_rhs': int(rhs.degree()),
         'exact_match_over_QQ[u]': ok,
         'eisenstein_part': '(1-u)(1-%du)' % q,
         'cuspidal_degree': int(d)})
    rec('B_verdict_q_%d' % q, ok)

    if q == 2:
        rec('C1_q2_factorisation_of_local_factor',
            [[str(f), int(m)] for f, m in lhs.factor()])
        # Ramanujan / graph-RH: cuspidal roots on |u| = 1/sqrt(q)
        rts = [abs(CDF(r)) for r, _ in cusp_local.roots(CDF)]
        tgt = float(1/sqrt(q))
        rec('C2_cuspidal_root_moduli_all_equal_1_over_sqrt_q',
            bool(max(abs(x - tgt) for x in rts) < 1e-10))
        rec('C3_target_and_spread',
            {'1/sqrt(q)': RealField(80)(tgt).str(digits=17),
             'max_dev': RealField(80)(max(abs(x - tgt) for x in rts)).str(digits=4)})

rec('D1_note',
    'The rational primes enter as the Hecke place q, one exact finite determinant each. '
    'The pi_d of receipt 209 are orbit counts at fixed q=2 and are NOT indexed by rational primes.')
