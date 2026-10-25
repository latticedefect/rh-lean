"""Receipt 215: the prograde/retrograde (+-t) decomposition of the Brandt trace, 2026-09-10.

Tom (2026-09-10): the additive rule comes from the trace of the orbits, prograde and retrograde.
Eichler-Selberg for Brandt matrices sums over t in Z with t^2 <= 4q, i.e. over the additive
splittings 4q = t^2 + |D| with BOTH orientations +-t.  Data collected, no verdict.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/215_prograde_retrograde_eichler.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
M = BrandtModule(p)
places = [2, 3, 5, 7, 11, 13]
rings = {3, 4, 7, 8}          # the four seam rings, receipt 108: D = -3, -4, -7, -8

def hurwitz(N):
    """Hurwitz class number H(N), N > 0, N = 0 or 3 mod 4; else 0."""
    if N <= 0 or N % 4 in (1, 2):
        return QQ(0)
    return QQ(QuadraticForm.hurwitz_class_number(N)) if hasattr(QuadraticForm, 'hurwitz_class_number') else None

# Sage: use the built-in
from sage.quadratic_forms.special_values import *
def H(N):
    if N < 0: return QQ(0)
    if N == 0: return QQ(-1)/12
    if N % 4 in (1, 2): return QQ(0)
    return QQ(hurwitz_class_number(N)) if 'hurwitz_class_number' in dir() else QQ(0)

# fall back to explicit computation via class numbers of orders
def Hclass(N):
    if N < 0: return QQ(0)
    if N == 0: return QQ(-1)/12
    if N % 4 in (1, 2): return QQ(0)
    tot = QQ(0)
    for f in divisors(ZZ(N).sqrt(prec=200).floor() + 1):
        if N % (f*f) != 0: continue
        D = -N // (f*f)
        if D % 4 not in (0, 1): continue
        if D == -3: tot += QQ(1)/3
        elif D == -4: tot += QQ(1)/2
        else:
            try:
                tot += QQ(QuadraticField(D, 'a').class_number()) if D % 4 == 1 else QQ(BinaryQF_reduced_representatives(D, primitive_only=False).__len__())
            except Exception:
                tot += QQ(len(BinaryQF_reduced_representatives(D, primitive_only=False)))
    return tot

for q in places:
    Bq = M.hecke_matrix(q).change_ring(ZZ)
    rows = []
    t = 0
    while t*t <= 4*q:
        D = 4*q - t*t
        rows.append({'t': int(t), 'orientations': 'both (+-)' if t > 0 else 'single (t=0)',
                     'abs_D': int(D), 'is_seam_ring': bool(D in rings),
                     'is_discriminant': bool(D % 4 in (0, 3))})
        t += 1
    rec('A_splittings_q_%d' % q,
        {'4q': int(4*q), 'tr(B_q)': int(Bq.trace()), 'splittings': rows,
         'seam_rings_hit': sorted(int(r['abs_D']) for r in rows if r['is_seam_ring'])})

# the specific structural question: which places produce the four seam rings
hits = {}
for q in places:
    got = sorted(4*q - t*t for t in range(0, ZZ(4*q).isqrt()+1) if (4*q - t*t) in rings)
    hits[str(q)] = [int(x) for x in got]
rec('B1_seam_rings_by_place', hits)
allhit = set()
for v in hits.values():
    allhit |= set(v)
rec('B2_union_over_q_2_and_3', sorted(int(x) for x in (set(hits['2']) | set(hits['3']))))
rec('B3_union_covers_all_four_rings', bool(set(hits['2']) | set(hits['3']) == rings))
rec('B4_q2_alone', sorted(int(x) for x in hits['2']))
rec('B5_q3_alone', sorted(int(x) for x in hits['3']))
rec('B6_all_places_union', sorted(int(x) for x in allhit))

# Tom's instances, read as t^2 + |D| = 4q
rec('C1_q7_t5', {'t': 5, 't^2': 25, '|D|': int(4*7 - 25), '4q': 28,
                 'note': 'the |t|=5 orientation pair at q=7 leaves |D|=3'})
rec('C2_q11_t6', {'t': 6, 't^2': 36, '|D|': int(4*11 - 36), '4q': 44,
                  'note': 'the |t|=6 orientation pair at q=11 leaves |D|=8'})
rec('C3_toms_sums', {'5+2': 7, '3+3+3+2': 11})
