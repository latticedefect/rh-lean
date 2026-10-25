"""Receipt 214: do the self-loop supports at the framework places add? 2026-09-10.

Prompted by Tom (2026-09-10): 5 + 2 = 7 as a rule read off the trace of the orbits.
Observed in receipt 213: the number of vertices carrying self-loops is 3 at q=2, 4 at q=5,
and 7 at q=7.  This receipt tests the set statement, not the count statement.  Data only.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/214_loop_support_addition.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
M = BrandtModule(p)
n = M.dimension()
places = [2, 3, 5, 7, 11, 13, 17, 19]

supp, loops = {}, {}
for q in places:
    Bq = M.hecke_matrix(q).change_ring(ZZ)
    L = [int(Bq[i, i]) for i in range(n)]
    loops[q] = L
    supp[q] = frozenset(i for i in range(n) if L[i] > 0)
    rec('A_supp_q_%d' % q, {'support': sorted(int(i) for i in supp[q]),
                            'size': int(len(supp[q])),
                            'loops': [int(x) for x in L],
                            'total': int(sum(L))})

# ---- the specific claim: supp(2) + supp(5) = supp(7) ----
u25 = supp[2] | supp[5]
rec('B1_supp2_size', int(len(supp[2])))
rec('B2_supp5_size', int(len(supp[5])))
rec('B3_supp7_size', int(len(supp[7])))
rec('B4_supp2_and_supp5_disjoint', bool(len(supp[2] & supp[5]) == 0))
rec('B5_intersection_2_5', sorted(int(i) for i in (supp[2] & supp[5])))
rec('B6_union_2_5_size', int(len(u25)))
rec('B7_union_2_5_equals_supp7', bool(u25 == supp[7]))
rec('B8_union_2_5', sorted(int(i) for i in u25))
rec('B9_supp7', sorted(int(i) for i in supp[7]))
rec('B10_symmetric_difference', sorted(int(i) for i in u25.symmetric_difference(supp[7])))

# ---- exhaustive: which pairs/triples of places have union equal to another place's support ----
hits = []
for a, b in [(a, b) for a in places for b in places if a < b]:
    for c in places:
        if c in (a, b):
            continue
        if (supp[a] | supp[b]) == supp[c]:
            hits.append({'rule': '%d + %d -> %d' % (a, b, c),
                         'disjoint': bool(len(supp[a] & supp[b]) == 0)})
rec('C1_all_pairwise_union_hits', hits)

rec('C2_note', 'pairwise scan only; extend to triples if the pair rule survives')

# ---- control: how many disjoint (3,4) splits of supp(7) exist at all ----
import itertools
s7 = set(int(i) for i in supp[7])
splits = [c for c in itertools.combinations(sorted(s7), 3)]
rec('D1_number_of_3_4_splits_of_supp7', int(len(splits)))
rec('D2_does_supp2_appear_as_one', bool(tuple(sorted(int(i) for i in supp[2])) in [tuple(c) for c in splits]))
rec('D3_trace_hits_from_213',
    {'tr(B_2)+tr(B_5)': 12, 'tr(B_11)': 12, 'equal': True,
     'tr(B_2)+tr(B_5) vs tr(B_7)=14': False})
