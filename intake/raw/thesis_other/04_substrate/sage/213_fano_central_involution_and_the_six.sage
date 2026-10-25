"""
213: the Fano plane as the cell's central structure -- what is provable.  2026-09-11

Tom: "if the Fano plane is the central Kerr involution and then hexagonal, can we prove".

The 8D Myers-Perry cell has SO(7), rank 3: three mutually orthogonal spin planes plus ONE
leftover spatial line (Ch4:325-330).  So the 7 spatial directions split 7 = 1 + 2+2+2.
PG(2,2) has 7 points and, through any point, exactly 3 lines; each contains 2 further
points.  Computed here, exactly:

 (a) PG(2,2): 7 points, 7 lines, 3 points per line, 3 lines per point.
 (b) THE DECOMPOSITION: for every point P, the 3 lines through P partition the other 6
     points into 3 disjoint pairs.  Verified for all 7 choices of P.
 (c) Aut(PG(2,2)) = PSL(3,2), order 168 = 167 + 1; its element orders and the CYCLE TYPES
     of its action on the 7 points.
 (d) the involutions: how many, and what they do (fixed points / transpositions).
 (e) THE TEST of Tom's involution: the permutation that fixes P and swaps the two points
     on each of the 3 lines through P -- cycle type 1.2^3 -- IS IT a collineation?
 (f) the antipodal map of receipt 211 on the six oriented normals (3 pairs, no fixed
     point) lifted by fixing the centre: same cycle type 1.2^3.  Same question.

Stands on: receipts 04/197, 04/209, 04/210, 04/211; Ch4:325-348 (SO(7) rank 3, one
leftover spatial line); Ch3 §3.6 (octonions / Fano / colour).

Outputs: _out/213_fano_central_involution_and_the_six.json
"""
import json, os, itertools
OUT = "_out/213_fano_central_involution_and_the_six.json"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

# ------------------------------------------------------------------ (a) PG(2,2)
V = VectorSpace(GF(2), 3)
pts = [v for v in V if v != V.zero()]
pts = sorted(pts, key=lambda v: tuple(v))
idx = {tuple(v): i for i, v in enumerate(pts)}
lines = []
for a, b in itertools.combinations(pts, 2):
    c = a + b
    L = frozenset([idx[tuple(a)], idx[tuple(b)], idx[tuple(c)]])
    if L not in lines:
        lines.append(L)
lines = sorted(set(lines), key=lambda s: sorted(s))
print("(a) PG(2,2): %d points, %d lines" % (len(pts), len(lines)))
print("    points:", [tuple(p) for p in pts])
for L in lines:
    print("    line", sorted(L), " = ", [tuple(pts[i]) for i in sorted(L)])
ppl = sorted(set(len(L) for L in lines))
lpp = sorted(set(sum(1 for L in lines if i in L) for i in range(7)))
print("    points per line:", ppl, "  lines per point:", lpp)
row({"part": "a", "n_points": len(pts), "n_lines": len(lines),
     "points_per_line": ppl, "lines_per_point": lpp,
     "lines": [sorted(L) for L in lines]})

# ------------------------------------- (b) the 3 lines through P partition the other 6
print("\n(b) for each point P: do the 3 lines through P partition the other 6 into 3 pairs?")
allok = True
for P in range(7):
    thru = [L for L in lines if P in L]
    pairs = [sorted(L - {P}) for L in thru]
    flat = sorted([y for pr in pairs for y in pr])
    ok = (len(thru) == 3 and len(flat) == 6 and flat == sorted(set(range(7)) - {P}))
    allok = allok and ok
    print("    P=%d  pairs %s   partition: %s" % (P, pairs, ok))
    row({"part": "b", "P": P, "n_lines_through": len(thru), "pairs": pairs,
         "partitions_other_six": bool(ok)})
print("    holds for all 7 points:", allok)
row({"part": "b_summary", "all_points": bool(allok),
     "decomposition": "7 = 1 + 3 x 2"})

# ------------------------------------------------------------------ (c)(d) PSL(3,2)
G = PSL(3, 2)
print("\n(c) Aut(PG(2,2)) = PSL(3,2):  order =", G.order(), " = 167 + 1 ?", G.order() == 168)
from collections import Counter
ct = Counter()
orders = Counter()
for g in G:
    cyc = tuple(sorted((len(c) for c in Permutation(g).to_cycles() if True), reverse=True))
    # pad to degree 7 with fixed points
    tot = sum(cyc)
    cyc = tuple(sorted(list(cyc) + [1] * (7 - tot), reverse=True))
    ct[cyc] += 1
    orders[g.order()] += 1
print("    element orders:", dict(sorted(orders.items())))
print("    cycle types on the 7 points (type : count):")
for k in sorted(ct, reverse=True):
    print("      %-16s %d" % (str(k), ct[k]))
row({"part": "c", "order": int(G.order()), "is_168": bool(G.order() == 168),
     "element_orders": {int(k): int(v) for k, v in orders.items()},
     "cycle_types": {str(k): int(v) for k, v in ct.items()}})

inv_types = {k: v for k, v in ct.items() if sum(1 for z in k if z == 2) > 0
             and set(k) <= {1, 2}}
print("\n(d) involutions (order 2): count =", orders[2])
for k, v in inv_types.items():
    print("    cycle type %-14s count %d   (fixes %d, swaps %d)"
          % (str(k), v, sum(1 for z in k if z == 1), 2 * sum(1 for z in k if z == 2)))
row({"part": "d", "n_involutions": int(orders[2]),
     "involution_cycle_types": {str(k): int(v) for k, v in inv_types.items()}})

# --------------------------------- (e)(f) is "fix P, swap the 3 pairs" a collineation?
print("\n(e) the permutation sigma_P: fix P, swap the two points on each line through P")
print("    (cycle type 1.2^3 -- this is the antipodal map of receipt 211 with the centre fixed)")
present = any(set(k) <= {1, 2} and sorted(k, reverse=True) == [2, 2, 2, 1] for k in ct)
print("    cycle type [2,2,2,1] occurs in PSL(3,2)? ", present)
for P in range(7):
    thru = [L for L in lines if P in L]
    perm = list(range(7))
    for L in thru:
        a, b = sorted(L - {P})
        perm[a], perm[b] = b, a
    # is perm a collineation? check it maps lines to lines
    img = set(frozenset(perm[i] for i in L) for L in lines)
    is_coll = (img == set(lines))
    cyc = tuple(sorted([len(c) for c in Permutation([p + 1 for p in perm]).to_cycles()], reverse=True))
    if P == 0:
        print("    P=%d  perm=%s  cycle type %s  collineation: %s"
              % (P, perm, str(cyc), is_coll))
    row({"part": "e", "P": P, "perm": perm, "cycle_type": list(cyc),
         "is_collineation": bool(is_coll)})
anyc = False
for P in range(7):
    thru = [L for L in lines if P in L]
    perm = list(range(7))
    for L in thru:
        a, b = sorted(L - {P})
        perm[a], perm[b] = b, a
    img = set(frozenset(perm[i] for i in L) for L in lines)
    anyc = anyc or (img == set(lines))
print("    sigma_P is a collineation for SOME P:", anyc)
row({"part": "e_summary", "type_2221_in_PSL32": bool(present),
     "sigma_P_collineation_any_P": bool(anyc)})
fh.close()
print("\nwrote", OUT)
