"""Receipt 218: extension test for receipts 216-217, 2026-09-10.

Tom (2026-09-10): "does it extend up or are you just fitting".
Two axes:
  (I)  deeper n at level 167  -- residual zero off squares, (p-1)/12 on squares
  (II) OTHER prime levels     -- if the same statements hold at p = 11..263 with (p-1)/12
       tracking p, the structure is not fitted to 167.
Also tested: whether the cuspidal-trace pattern (positive run through q=7, zero at q=11)
is a property of 167 or generic.  Data.
"""

from sage.all import *
import json, time
from pathlib import Path

t0 = time.time()
res = {}
outp = Path('_out/218_does_it_extend_or_is_it_fitting.json')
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
                if kr == -1:   tot += w(D)*h_disc(D)
                elif kr == 0:  tot += w(D)*h_disc(D)/2      # ramified: involution identifies +-s
        f += 1
    return tot

def residual_table(p, NMAX):
    M = BrandtModule(p)
    out = []
    for n in range(1, NMAX+1):
        if gcd(n, p) != 1: continue
        trn = ZZ(M.hecke_matrix(n).trace())
        S = ZZ(4*n).isqrt()
        ell = sum(H_p(4*n - s*s, p) for s in range(-S, S+1) if s*s < 4*n)
        out.append((n, ZZ(n).is_square(), QQ(trn) - ell))
    return out

# ---------- (I) deeper n at 167 ----------
tab = residual_table(167, 200)
nonsq = [r for r in tab if not r[1]]
sq    = [r for r in tab if r[1]]
rec('I1_n_range', {'NMAX': 200, 'tested': int(len(tab)), 'squares': int(len(sq))})
rec('I2_residual_zero_off_squares_to_200', bool(all(r[2] == 0 for r in nonsq)))
rec('I3_residual_on_squares', sorted(set(str(r[2]) for r in sq)))
rec('I4_squares_seen', [int(r[0]) for r in sq])
rec('I5_constant_and_equals_p_minus_1_over_12',
    bool(len(set(r[2] for r in sq)) == 1 and list(set(r[2] for r in sq))[0] == QQ(167-1)/12))
print('   [I done %.1fs]' % (time.time()-t0), flush=True)

# ---------- (II) other prime levels ----------
levels = [11, 23, 37, 53, 101, 197, 263]
rows = []
for p in levels:
    t = residual_table(p, 50)
    ns = [r for r in t if not r[1]]
    ss = [r for r in t if r[1]]
    consts = sorted(set(r[2] for r in ss))
    rows.append({'p': int(p), 'dim': int(BrandtModule(p).dimension()),
                 'residual_zero_off_squares': bool(all(r[2] == 0 for r in ns)),
                 'residual_on_squares': [str(c) for c in consts],
                 'constant_on_squares': bool(len(consts) == 1),
                 '(p-1)/12': str(QQ(p-1)/12),
                 'matches_mass_formula': bool(len(consts) == 1 and consts[0] == QQ(p-1)/12)})
    rec('II_level_%d' % p, rows[-1])
    print('   [level %d done %.1fs]' % (p, time.time()-t0), flush=True)

rec('II1_all_levels_zero_off_squares', bool(all(r['residual_zero_off_squares'] for r in rows)))
rec('II2_all_levels_match_mass_formula', bool(all(r['matches_mass_formula'] for r in rows)))

# ---------- primality criterion at other levels ----------
prim = []
for p in [11, 37, 101, 197, 263]:
    M = BrandtModule(p); d = M.dimension(); ones = vector(QQ, [1]*d)
    det = [n for n in range(2, 61) if gcd(n, p) == 1 and ZZ((M.hecke_matrix(n)*ones)[0]) == n+1]
    tru = [n for n in range(2, 61) if gcd(n, p) == 1 and ZZ(n).is_prime()]
    prim.append({'p': int(p), 'exact': bool(det == tru), 'n_detected': int(len(det))})
    rec('III_primality_level_%d' % p, prim[-1])
rec('III1_primality_exact_all_levels', bool(all(x['exact'] for x in prim)))

# ---------- is the 2,3,5,7 -> 11 cuspidal pattern special to 167? ----------
pat = []
for p in [167, 11, 23, 37, 53, 101, 197, 263, 349]:
    S = CuspForms(Gamma0(p), 2)
    seq = [(int(q), int(S.hecke_matrix(q).trace())) for q in [2,3,5,7,11,13,17,19] if q != p]
    pat.append({'p': int(p), 'cusp_traces': seq,
                'positive_run_through_7': bool(all(c > 0 for q, c in seq if q <= 7)),
                'zero_at_11': bool(any(q == 11 and c == 0 for q, c in seq))})
    rec('IV_pattern_level_%d' % p, pat[-1])
rec('IV1_levels_with_positive_run_through_7',
    [x['p'] for x in pat if x['positive_run_through_7']])
rec('IV2_levels_with_zero_at_11', [x['p'] for x in pat if x['zero_at_11']])
rec('V_elapsed_s', RealField(60)(time.time()-t0).str(digits=5))
