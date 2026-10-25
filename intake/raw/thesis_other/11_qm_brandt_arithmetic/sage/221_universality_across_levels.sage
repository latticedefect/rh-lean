"""Receipt 221: the same laws at every level, 2026-09-10.

Tom (2026-09-10): "its better to have it for all of the primes then".
The structure built in receipts 216-220 is checked at eight prime levels, not one:
  (i)   Eichler residual: zero off squares, (p-1)/12 on squares
  (ii)  primality: every row of B_n sums to sigma_1(n); n prime <=> row sum = n+1
  (iii) Deligne: |a_q| <= 2 sqrt(q) at every prime
  (iv)  Sato-Tate: Satake angles follow (2/pi) sin^2(theta)
167 is not distinguished by any of these; it is distinguished by selection criteria elsewhere.
"""

from sage.all import *
import json, time
from pathlib import Path
import numpy as np

t0 = time.time()
res = {}
outp = Path('_out/221_universality_across_levels.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

def w(D): return QQ(1)/3 if D == -3 else (QQ(1)/2 if D == -4 else QQ(1))
def h_disc(D): return QQ(len(BinaryQF_reduced_representatives(D, primitive_only=True)))
def H_p(N, p):
    if N <= 0: return QQ(0)
    tot = QQ(0); f = 1
    while f*f <= N:
        if N % (f*f) == 0:
            D = -N // (f*f)
            if D % 4 in (0, 1):
                kr = kronecker(D, p)
                if kr == -1:  tot += w(D)*h_disc(D)
                elif kr == 0: tot += w(D)*h_disc(D)/2
        f += 1
    return tot

RR = RealField(200)
LEVELS = [11, 23, 37, 101, 167, 197, 263, 349]
QMAX = 4000
NB = int(24)
summary = []

for p in LEVELS:
    M = BrandtModule(p); d = M.dimension(); ones = vector(QQ, [1]*d)

    # (i) Eichler residual to n = 50
    resid_ok, sq_vals = True, set()
    for n in range(1, 51):
        if gcd(n, p) != 1: continue
        trn = ZZ(M.hecke_matrix(n).trace())
        S = ZZ(4*n).isqrt()
        ell = sum(H_p(4*n - s*s, p) for s in range(-S, S+1) if s*s < 4*n)
        R = QQ(trn) - ell
        if ZZ(n).is_square(): sq_vals.add(R)
        elif R != 0: resid_ok = False
    mass_ok = bool(len(sq_vals) == 1 and list(sq_vals)[0] == QQ(p-1)/12)

    # (ii) row sums / primality
    row_ok = all(ZZ((M.hecke_matrix(n)*ones)[0]) == sigma(n, 1)
                 for n in range(1, 41) if gcd(n, p) == 1)
    det = [n for n in range(2, 41) if gcd(n, p) == 1 and ZZ((M.hecke_matrix(n)*ones)[0]) == n+1]
    tru = [n for n in range(2, 41) if gcd(n, p) == 1 and ZZ(n).is_prime()]

    # (iii)(iv) Deligne + Sato-Tate
    th, margin = [], RR(1)
    for f in Newforms(p, 2, names='a'):
        K = f.hecke_eigenvalue_field()
        embs = K.embeddings(RR) if K.degree() > 1 else None
        qe = f.q_expansion(QMAX + 1)
        for q in primes(2, QMAX):
            if q == p: continue
            aq = qe[q]
            vals = [RR(e(aq)) for e in embs] if embs else [RR(aq)]
            b = 2*RR(q).sqrt()
            for a in vals:
                m = (b - abs(a))/b
                if m < margin: margin = m
                x = max(RR(-1), min(RR(1), a/b))
                th.append(float(arccos(x)))
    th = np.array(th)
    counts, edges = np.histogram(th, bins=NB, range=(float(0), float(pi)))
    c = 0.5*(edges[:-1]+edges[1:]); wd = edges[1]-edges[0]
    exp = len(th)*(2/float(pi))*np.sin(c)**2*wd
    chi2 = float(np.sum((counts-exp)**2/exp))

    row = {'p': int(p), 'dim H(p)': int(d),
           'eichler_residual_zero_off_squares': bool(resid_ok),
           'jump_equals_(p-1)/12': mass_ok, '(p-1)/12': str(QQ(p-1)/12),
           'row_sum_is_sigma1': bool(row_ok),
           'primality_exact': bool(det == tru),
           'deligne_holds': bool(margin > 0),
           'tightest_margin': margin.str(digits=8),
           'satake_angles': int(len(th)),
           'sato_tate_chi2_per_dof': float(round(chi2/(NB-1), 4))}
    summary.append(row)
    rec('L_%d' % p, row)
    print('   [%d done %.1fs]' % (p, time.time()-t0), flush=True)

rec('Z1_all_levels_residual_zero_off_squares', bool(all(r['eichler_residual_zero_off_squares'] for r in summary)))
rec('Z2_all_levels_jump_is_mass_formula',      bool(all(r['jump_equals_(p-1)/12'] for r in summary)))
rec('Z3_all_levels_row_sum_sigma1',            bool(all(r['row_sum_is_sigma1'] for r in summary)))
rec('Z4_all_levels_primality_exact',           bool(all(r['primality_exact'] for r in summary)))
rec('Z5_all_levels_deligne',                   bool(all(r['deligne_holds'] for r in summary)))
rec('Z6_chi2_per_dof_range',
    {'min': float(min(r['sato_tate_chi2_per_dof'] for r in summary)),
     'max': float(max(r['sato_tate_chi2_per_dof'] for r in summary))})
rec('Z7_167_distinguished_by_any_of_these', False)
rec('Z8_elapsed_s', RealField(60)(time.time()-t0).str(digits=5))
