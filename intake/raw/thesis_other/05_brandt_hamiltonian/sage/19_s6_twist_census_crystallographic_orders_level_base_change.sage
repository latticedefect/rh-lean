"""
19_s6_twist_census_crystallographic_orders_level_base_change.sage — 2026-08-23

Three integer censuses around Refs/_inbox/s6.pdf (the (3,4,inf) torus-fibred
threefold with pi_1 = Z/|p|, p = 12 l0 - 4 l1 - 3 l2, admissible iff 3 does not
divide l1 and l2 is odd; Thm 7.17, Prop 5.6).

A. Twist census: |p| over admissible (l0, l1, l2) in a box; residues mod 12;
   coverage of integers coprime to 6; minimal-|l|-sum representations of a list
   of target integers (framework constants and the level primes).
B. Finite-order elements of GL_4(Z) by cyclotomic characteristic polynomial:
   order and rank of the fixed sublattice; orders admitting a rank-2 fixed
   sublattice; coprime pairs among them. SL_2(Z) cores: finite-order elements
   in an entry box, and for pairs (order a, order b) the attainable traces of
   the product (trace 2 = unipotent, trace -2 = minus unipotent).
C. Gamma_0(p) data for p in {163,167,173,181,197,263,349}: index, nu_2, nu_3,
   genus, cusps and widths, points of X_0(p) over j = 1728 and j = 0 split by
   ramification, and the cusp-filling Euler numbers 2 w^2 of the pulled-back
   family (Remark 2.9 of the paper: |det B_0| = k gives k hexagons).
D. For multiplicity pairs (m1, m2): min |m1 m2 l0 - m2 l1 - m1 l2| over
   gcd(l1, m1) = gcd(l2, m2) = 1, compared with gcd(m1, m2).

Output: _out/19_s6_twist_census_crystallographic_orders_level_base_change.{txt,json}
"""
import json, os
from itertools import product, combinations_with_replacement

here = os.path.dirname(os.path.abspath(__file__))
outdir = os.path.join(here, "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "19_s6_twist_census_crystallographic_orders_level_base_change")
OUT = {}

# ---------------- A. twist census ----------------
def p_of(l0, l1, l2):
    return 12 * l0 - 4 * l1 - 3 * l2
L0, L1, L2 = range(0, 41), range(-9, 10), range(-11, 12)
adm = [(a, b, c) for a in L0 for b in L1 for c in L2 if b % 3 != 0 and c % 2 == 1]
vals = {}
for (a, b, c) in adm:
    v = abs(p_of(a, b, c))
    key = abs(a) + abs(b) + abs(c)
    if v not in vals or key < vals[v][0]:
        vals[v] = (key, (a, b, c))
attained = sorted(vals)
A = {}
A["n_admissible_twists"] = len(adm)
A["all_|p|_coprime_to_6"] = bool(all(gcd(v, 6) == 1 for v in attained if v != 0))
A["zero_attained"] = bool(0 in vals)
A["residues_mod_12_of_p"] = sorted(set(p_of(*t) % 12 for t in adm))
A["residue_class_by_(l1 mod 3, l2 mod 4)"] = {str((b % 3, c % 4)): sorted(set(p_of(a, b, c) % 12 for a in L0)) for b in (1, 2) for c in (1, 3)}
cop6 = [n for n in range(1, 481) if gcd(n, 6) == 1]
A["coverage_coprime_to_6_up_to_480"] = {"n_targets": len(cop6), "n_missing": len([n for n in cop6 if n not in vals]), "missing": [n for n in cop6 if n not in vals][:20]}
targets = [1, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 137, 163, 167, 173, 181, 197, 263, 349]
A["minimal_representations"] = {str(n): {"twist_(l0,l1,l2)": vals[n][1], "12*l0": 12 * vals[n][1][0], "-4*l1-3*l2": -4 * vals[n][1][1] - 3 * vals[n][1][2], "n mod 12": n % 12} if n in vals else None for n in targets}
CLASSES = {11: (1, -1), 5: (1, 1), 7: (2, -1), 1: (2, 1)}
A["class_representations"] = {}
for n in targets:
    l1, l2 = CLASSES[n % 12]
    l0 = (n + 4 * l1 + 3 * l2) // 12
    A["class_representations"][str(n)] = {"(l1,l2)": (l1, l2), "l0": int(l0), "12*l0": 12 * int(l0), "obstruction_4l1+3l2": 4 * l1 + 3 * l2, "check": bool(p_of(l0, l1, l2) == n)}
OUT["A_twist_census"] = A

# ---------------- B. crystallographic restriction ----------------
phi = {m: int(euler_phi(m)) for m in range(1, 13)}
ms = [m for m in phi if phi[m] <= 4]
combos = []
for k in range(1, 5):
    for c in combinations_with_replacement(ms, k):
        if sum(phi[m] for m in c) == 4:
            combos.append(c)
Btab = []
for c in combos:
    Btab.append({"charpoly_cyclotomic_factors": list(c), "order": int(lcm(list(c))), "fixed_rank": int(c.count(1)), "det": int(prod((-1) ** phi[m] if m == 1 else 1 for m in c)) if False else None})
orders_all = sorted(set(r["order"] for r in Btab))
orders_fix2 = sorted(set(r["order"] for r in Btab if r["fixed_rank"] >= 2))
B = {"charpoly_table": Btab, "orders_in_GL4Z": orders_all, "orders_with_rank>=2_fixed_sublattice": orders_fix2,
     "coprime_pairs_from_those_(excluding_1)": [(a, b) for a in orders_fix2 for b in orders_fix2 if 1 < a < b and gcd(a, b) == 1],
     "orders_with_rank>=2_fixed_and_order_5": [r for r in Btab if r["order"] == 5]}
# SL2(Z) cores
box = range(-3, 4)
fin = {}
for a, b, c, d in product(box, repeat=4):
    M = matrix(ZZ, [[a, b], [c, d]])
    if M.det() != 1:
        continue
    for k in range(1, 13):
        if M**k == identity_matrix(ZZ, 2):
            fin.setdefault(k, []).append(M)
            break
B["SL2Z_finite_order_counts_in_box_[-3,3]"] = {str(k): len(v) for k, v in sorted(fin.items())}
B["SL2Z_order2_elements"] = [[list(r) for r in M.rows()] for M in fin.get(2, [])]
def traces(o1, o2):
    return sorted(set(int((X * Y).trace()) for X in fin.get(o1, []) for Y in fin.get(o2, [])))
B["product_traces"] = {"(3,4)": traces(3, 4), "(2,3)": traces(2, 3), "(6,4)": traces(6, 4), "(3,3)": traces(3, 3), "(4,4)": traces(4, 4), "(2,4)": traces(2, 4), "(6,3)": traces(6, 3)}
X = matrix(ZZ, [[-1, 1], [-1, 0]]); Y = matrix(ZZ, [[0, -1], [1, 0]])
B["paper_cores"] = {"X_order": int(min(k for k in range(1, 13) if X**k == identity_matrix(ZZ, 2))), "Y_order": int(min(k for k in range(1, 13) if Y**k == identity_matrix(ZZ, 2))), "XY": [list(r) for r in (X * Y).rows()], "trace_XY": int((X * Y).trace())}
B["n_(3,4)_pairs_with_trace_2"] = int(sum(1 for Xm in fin.get(3, []) for Ym in fin.get(4, []) if (Xm * Ym).trace() == 2))
B["n_(2,3)_pairs_with_trace_2"] = int(sum(1 for Xm in fin.get(2, []) for Ym in fin.get(3, []) if (Xm * Ym).trace() == 2))
B["n_(6,4)_pairs_with_trace_2"] = int(sum(1 for Xm in fin.get(6, []) for Ym in fin.get(4, []) if (Xm * Ym).trace() == 2))
B["n_(6,4)_pairs_with_trace_-2"] = int(sum(1 for Xm in fin.get(6, []) for Ym in fin.get(4, []) if (Xm * Ym).trace() == -2))
OUT["B_crystallographic_restriction"] = B

# ---------------- C. level primes ----------------
C = {}
for p in [163, 167, 173, 181, 197, 263, 349]:
    G = Gamma0(p)
    idx, n2, n3 = int(G.index()), int(G.nu2()), int(G.nu3())
    cusps = G.cusps()
    widths = sorted(int(G.cusp_width(c)) for c in cusps)
    C[str(p)] = {"index": idx, "nu2": n2, "nu3": n3, "genus": int(G.genus()), "ncusps": len(cusps), "cusp_widths": widths,
                 "p mod 12": p % 12,
                 "points_over_j1728": {"unramified(monodromy T2, order 4)": n2, "ramified_index_2 (monodromy T2^2, order 2)": (idx - n2) // 2, "total": n2 + (idx - n2) // 2},
                 "points_over_j0": {"unramified(monodromy T1, order 3)": n3, "ramified_index_3 (monodromy trivial)": (idx - n3) // 3, "total": n3 + (idx - n3) // 3},
                 "cusp_filling_euler_2w^2": [2 * w * w for w in widths], "sum_cusp_euler": int(sum(2 * w * w for w in widths)),
                 "12*genus_vs_p": {"12g": 12 * int(G.genus()), "p+1": p + 1}}
OUT["C_level_primes"] = C

# ---------------- D. multiplicity pairs ----------------
D = {}
for (m1, m2) in [(2, 3), (3, 4), (2, 4), (3, 6), (4, 6), (3, 5), (4, 5), (5, 6), (5, 7)]:
    best = None
    res = set()
    for l0 in range(-3, 4):
        for l1 in range(-12, 13):
            if gcd(l1, m1) != 1:
                continue
            for l2 in range(-12, 13):
                if gcd(l2, m2) != 1:
                    continue
                v = abs(m1 * m2 * l0 - m2 * l1 - m1 * l2)
                res.add(v % (m1 * m2))
                if best is None or v < best:
                    best = v
    D[str((m1, m2))] = {"lcm_coefficient": m1 * m2, "min_|p|": int(best), "gcd": int(gcd(m1, m2)), "residues_mod_m1m2": sorted(res)}
OUT["D_multiplicity_pairs"] = D

with open(base + ".json", "w") as fh:
    json.dump(OUT, fh, indent=1, default=str)

lines = ["19_s6_twist_census_crystallographic_orders_level_base_change — 2026-08-23", ""]
lines.append("A. twist census: admissible twists %d; all |p| coprime to 6: %s; zero attained: %s; residues mod 12: %s" % (A["n_admissible_twists"], A["all_|p|_coprime_to_6"], A["zero_attained"], A["residues_mod_12_of_p"]))
lines.append("   residue by (l1 mod 3, l2 mod 4): %s" % A["residue_class_by_(l1 mod 3, l2 mod 4)"])
lines.append("   coverage of n<=480 coprime to 6: %s" % A["coverage_coprime_to_6_up_to_480"])
lines.append("   %6s %14s %8s %12s %8s" % ("n", "(l0,l1,l2)", "12*l0", "-4l1-3l2", "n mod 12"))
for n in targets:
    r = A["minimal_representations"][str(n)]
    lines.append("   %6d %14s %8d %12d %8d" % (n, r["twist_(l0,l1,l2)"], r["12*l0"], r["-4*l1-3*l2"], r["n mod 12"]) if r else "   %6d  not attained in box" % n)
lines.append("   class representations (residue class -> minimal (l1,l2); l0 = (n + 4 l1 + 3 l2)/12):")
lines.append("   %6s %8s %6s %8s %12s %6s" % ("n", "(l1,l2)", "l0", "12*l0", "4l1+3l2", "check"))
for n in targets:
    r = A["class_representations"][str(n)]
    lines.append("   %6d %8s %6d %8d %12d %6s" % (n, r["(l1,l2)"], r["l0"], r["12*l0"], r["obstruction_4l1+3l2"], r["check"]))
lines.append("")
lines.append("B. GL4(Z) finite order by cyclotomic charpoly (factors -> order, fixed rank):")
for r in Btab:
    lines.append("   %-22s order %2d  fixed rank %d" % (r["charpoly_cyclotomic_factors"], r["order"], r["fixed_rank"]))
lines.append("   orders in GL4(Z): %s" % B["orders_in_GL4Z"])
lines.append("   orders with a rank>=2 fixed sublattice: %s" % B["orders_with_rank>=2_fixed_sublattice"])
lines.append("   coprime pairs among them: %s" % B["coprime_pairs_from_those_(excluding_1)"])
lines.append("   SL2(Z) finite-order counts in box: %s ; order-2 elements: %s" % (B["SL2Z_finite_order_counts_in_box_[-3,3]"], B["SL2Z_order2_elements"]))
lines.append("   product traces by (order a, order b): %s" % B["product_traces"])
lines.append("   paper cores: %s" % B["paper_cores"])
lines.append("   #(3,4) pairs with trace 2: %d ; #(2,3) pairs with trace 2: %d ; #(6,4) trace 2: %d ; #(6,4) trace -2: %d" % (B["n_(3,4)_pairs_with_trace_2"], B["n_(2,3)_pairs_with_trace_2"], B["n_(6,4)_pairs_with_trace_2"], B["n_(6,4)_pairs_with_trace_-2"]))
lines.append("")
lines.append("C. Gamma0(p): index nu2 nu3 genus ncusps widths | over 1728: unram/ram2/total | over 0: unram/ram3/total | cusp Euler 2w^2 | 12g vs p+1")
for p, r in C.items():
    lines.append("   p=%s: %d %d %d %d %d %s | %d/%d/%d | %d/%d/%d | %s sum %d | %s" % (p, r["index"], r["nu2"], r["nu3"], r["genus"], r["ncusps"], r["cusp_widths"],
                 r["points_over_j1728"]["unramified(monodromy T2, order 4)"], r["points_over_j1728"]["ramified_index_2 (monodromy T2^2, order 2)"], r["points_over_j1728"]["total"],
                 r["points_over_j0"]["unramified(monodromy T1, order 3)"], r["points_over_j0"]["ramified_index_3 (monodromy trivial)"], r["points_over_j0"]["total"],
                 r["cusp_filling_euler_2w^2"], r["sum_cusp_euler"], r["12*genus_vs_p"]))
lines.append("")
lines.append("D. multiplicity pairs (m1,m2): lcm coeff, min |p| over gcd(l1,m1)=gcd(l2,m2)=1, gcd(m1,m2), residues mod m1m2")
for k, r in D.items():
    lines.append("   %-8s coeff %2d  min|p| %d  gcd %d  residues %s" % (k, r["lcm_coefficient"], r["min_|p|"], r["gcd"], r["residues_mod_m1m2"]))
txt = "\n".join(lines)
with open(base + ".txt", "w") as fh:
    fh.write(txt + "\n")
print(txt)
