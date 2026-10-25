# 133_mass_free_selection_chase.sage  (2026-09-05)
# The chase: mass-free invariants per prime, scored for isolating the framework levels {167, 197, 263, 349} (and within H-classes).
# Invariants (exact-map data from 123/123b/123c/129b/132 + arithmetic computed here): H, b1, kappa*, |shed|, rings shed, shed trace,
# core trace, golden factor x^2+x-1 | charpoly(B_2(p)) ?, golden factor in the CORE charpoly ?, girth, |Aut|, #triangles, #negative
# initial edges (129 for p<200), Eisenstein share shed.  For each invariant: the set of primes sharing the levels' values.  Data only.
import json, os
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
fx = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; fx[int(r["p"])] = r
comp = {r["p"]: r for r in json.load(open(os.path.join(OUT, "132_shed_composition_colour_trace.json")))}
LEVELS = [167, 197, 263, 349]
x = polygen(QQ, 'x'); golden = x^2 + x - 1
rows = {}
for p in sorted(fx):
    r = fx[p]; nn = r["dim"]
    if nn < 3 or r["kappa_min"] is None: continue
    B = BrandtModule(p).hecke_matrix(2); G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    if not G.is_connected(): continue
    S = sorted(int(v) for v in r["shed"]); core = [v for v in range(nn) if v not in S]
    cp = B.charpoly(); cpc = B.matrix_from_rows_and_columns(core, core).charpoly()
    c = comp.get(p, {})
    rows[p] = dict(H=nn, b1=G.size()-nn+1, kappa=round(0.5*(r["kappa_min"]+r["kappa_max"]), 4), n_shed=len(S), rings=tuple(c.get("rings", [])),
                   tr_shed=c.get("tr_shed"), tr_core=c.get("tr_core"), golden_full=bool(golden.divides(cp)), golden_core=bool(golden.divides(cpc)),
                   girth=int(G.girth()) if G.girth() != Infinity else 0, aut=int(G.automorphism_group().order()), triangles=int(G.triangles_count()),
                   Hmod24=int(nn % 24), pmod24=int(p % 24), pmod12=int(p % 12))
print("%5s %3s %3s %8s %5s %-22s %3s %3s %6s %6s %5s %4s %4s %5s" % ("p", "H", "b1", "kappa*", "shed", "rings", "trS", "trC", "gold", "goldC", "girth", "aut", "tri", "p%24"))
for p, v in rows.items():
    print("%5d %3d %3d %8.4f %5d %-22s %3s %3s %6s %6s %5d %4d %4d %5d %s" % (p, v["H"], v["b1"], v["kappa"], v["n_shed"], v["rings"], v["tr_shed"], v["tr_core"], v["golden_full"], v["golden_core"], v["girth"], v["aut"], v["triangles"], v["pmod24"], "<== level" if p in LEVELS else ""))
print("\nper-invariant: primes sharing the LEVELS' value(s)  (an invariant isolates the levels if this set == the levels)")
for inv in ("golden_full", "golden_core", "girth", "aut", "triangles", "n_shed", "tr_shed", "tr_core", "pmod24", "pmod12", "Hmod24"):
    lv = set(rows[p][inv] for p in LEVELS if p in rows); share = sorted(p for p in rows if rows[p][inv] in lv)
    print("  %-12s level values %-20s shared by %2d primes: %s" % (inv, sorted(lv, key=str), len(share), share if len(share) <= 30 else str(share[:30]) + " ..."))
print("\ngolden factor in charpoly(B_2(p)): primes with it:", [p for p in rows if rows[p]["golden_full"]])
print("golden factor surviving in the core:", [p for p in rows if rows[p]["golden_core"]])
print("H-classes of the levels: H=15:", [p for p in rows if rows[p]["H"] == 15], "H=17:", [p for p in rows if rows[p]["H"] == 17], "H=23:", [p for p in rows if rows[p]["H"] == 23], "H=29:", [p for p in rows if rows[p]["H"] == 29])
json.dump({str(p): {k: (list(v) if isinstance(v, tuple) else v) for k, v in rows[p].items()} for p in rows}, open(os.path.join(OUT, "133_mass_free_selection_chase.json"), "w"), indent=1, default=str)
