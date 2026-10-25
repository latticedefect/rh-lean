"""Receipt 213: additive structure on the framework places from orbit traces, 2026-09-10.

Tom's proposal (2026-09-10): the rules for adding come from the trace of the orbits;
instances given, 5 + 2 = 7 and 3 + 3 + 3 + 2 = 11.
Data collected here, no verdict: traces, self-loop counts and Eichler decompositions at the
framework places, plus the candidate groupings of 7 and 11.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/213_additive_rules_from_orbit_traces.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print('  ' + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
M = BrandtModule(p)
n = M.dimension()
places = [2, 3, 5, 7, 11, 13]

# ---- (1) traces and self-loops at each place ----
rows = []
for q in places:
    Bq = M.hecke_matrix(q).change_ring(ZZ)
    loops = [int(Bq[i, i]) for i in range(n)]
    dist = {}
    for L in loops:
        dist[str(L)] = int(dist.get(str(L), 0) + 1)
    rows.append({'q': int(q), 'tr(B_q)': int(Bq.trace()), 'row_sum': int(sum(Bq[0, j] for j in range(n))),
                 'loop_counts_distribution': dist,
                 'n_vertices_with_loops': int(sum(1 for L in loops if L > 0)),
                 'total_loops': int(sum(loops))})
    rec('A_place_q_%d' % q, rows[-1])

rec('A1_trace_sequence', [r['tr(B_q)'] for r in rows])
rec('A2_total_loops_sequence', [r['total_loops'] for r in rows])

# ---- (2) Eichler decompositions 4q = t^2 + |D| ----
for q in places:
    dec = []
    t = 0
    while t*t <= 4*q:
        dec.append({'t': int(t), '4q - t^2': int(4*q - t*t)})
        t += 1
    rec('B_eichler_4q_minus_t2_q_%d' % q, dec)

# ---- (3) the candidate groupings of the spin counts 3, 7, 11 ----
rec('C1_spin_counts_S_8k', {'k=1': 3, 'k=2': 7, 'k=3': 11})
rec('C2_cell_rule_3k_plus_k_minus_1',
    {'k=1': '3*1 + 0 = 3', 'k=2': '3*2 + 1 = 7', 'k=3': '3*3 + 2 = 11'})
rec('C3_toms_groupings',
    {'7': '5 + 2  (S + q)', '11': '3 + 3 + 3 + 2  (3*n_c + q)'})
rec('C4_agreement_on_11',
    bool(3*3 + 2 == 11 and 3*3 + (3-1) == 11))
rec('C5_seven_two_readings',
    {'cell rule': '3 + 3 + 1 = 7 (two cells, one join)',
     'toms': '5 + 2 = 7 (S + q)',
     'both_equal_7': bool(3+3+1 == 7 and 5+2 == 7),
     'note': 'the two groupings differ; nothing computed here selects between them'})

# ---- (4) framework additive identities already in the thesis ----
sigma1, S_, beta0, n_c, q0, b_ = 4, 5, 11, 3, 2, 7
rec('D1_beta0_is_2S_plus_1', bool(beta0 == 2*S_ + 1))
rec('D2_sigma1_plus_S_plus_beta0_is_20', bool(sigma1 + S_ + beta0 == 20 == sigma1*S_))
rec('D3_b_is_S_plus_q', bool(b_ == S_ + q0))
rec('D4_beta0_is_3nc_plus_q', bool(beta0 == 3*n_c + q0))
rec('D5_b_is_2nc_plus_1', bool(b_ == 2*n_c + 1))

# ---- (5) do the traces themselves realise these sums? ----
tr = {r['q']: r['tr(B_q)'] for r in rows}
rec('E1_traces', {str(k): int(v) for k, v in tr.items()})
rec('E2_tr2_plus_tr5_vs_tr7', {'tr(B_2)+tr(B_5)': int(tr[2]+tr[5]), 'tr(B_7)': int(tr[7]),
                               'equal': bool(tr[2]+tr[5] == tr[7])})
rec('E3_3tr3_plus_tr2_vs_tr11', {'3*tr(B_3)+tr(B_2)': int(3*tr[3]+tr[2]), 'tr(B_11)': int(tr[11]),
                                 'equal': bool(3*tr[3]+tr[2] == tr[11])})
rec('E4_loops', {str(r['q']): r['total_loops'] for r in rows})
lo = {r['q']: r['total_loops'] for r in rows}
rec('E5_loops_2_plus_5_vs_7', {'sum': int(lo[2]+lo[5]), 'loops_7': int(lo[7]),
                               'equal': bool(lo[2]+lo[5] == lo[7])})
