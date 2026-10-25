# 132_shed_composition_colour_trace.sage  (2026-09-05)
# Shed composition across the curved phase: for each prime with a non-empty exact-map shed set (123/123b, rings from 123c):
# |shed|, the force rings shed (omega = -3 colour/strong, i = -4 EM, sqrt-7 = -7 gravity) and their covers, the self-loop trace on the
# shed set vs the core (the Ch4 s4.6.6 'colour trace' split: 3 + 1 at 167), the Eisenstein (all-ones) share shed, kappa*, b1.
# Marks the framework levels.  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
fx = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; fx[int(r["p"])] = r
ident = {}
for l in open(os.path.join(OUT, "123c_cm_identification_of_exact_shed.jsonl")):
    r = json.loads(l)["row"]; ident[int(r["p"])] = r
levels = {167: "vacuum", 197: "electron", 263: "muon", 349: "tau", 107: "onset"}
ring = {-3: "ω", -4: "i", -7: "√-7", -12: "ω(2)", -27: "ω(3)", -16: "i(2)", -28: "√-7(2)"}
print("%5s %-8s %3s %5s %-22s %7s %6s %7s %6s %8s" % ("p", "level", "H", "|shed|", "rings shed", "tr(shed)", "tr(core)", "eis-shed", "b1", "kappa*"))
rows = []
for p in sorted(fx):
    r = fx[p]; S = sorted(int(v) for v in r["shed"])
    if not S: continue
    B = BrandtModule(p).hecke_matrix(2); nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    b1 = G.size() - nn + 1
    trS = sum(int(B[v,v]) for v in S); trC = sum(int(B[v,v]) for v in range(nn) if v not in S)
    Ds = sorted(set(D for x in ident[p]["shed_ident"] for D in x[3])) if p in ident else []
    names = [ring.get(D, str(D)) for D in Ds]
    forces = sum(1 for D in Ds if D in (-3, -4, -7))
    k = 0.5*(r["kappa_min"] + r["kappa_max"])
    rows.append(dict(p=p, level=levels.get(p, ""), H=nn, n_shed=len(S), rings=Ds, tr_shed=trS, tr_core=trC, eis_shed=len(S)/nn, b1=b1, kappa=k, n_forces=forces))
    print("%5d %-8s %3d %5d %-22s %7d %6d %7.3f %6d %8.4f" % (p, levels.get(p, ""), nn, len(S), " ".join(names), trS, trC, len(S)/nn, b1, k))
print("\nprimes shedding all three force rings:", [r["p"] for r in rows if r["n_forces"] == 3])
print("primes with shed trace = 3 = n_c:", [r["p"] for r in rows if r["tr_shed"] == 3], "; core trace = 1:", [r["p"] for r in rows if r["tr_core"] == 1])
print("primes with (tr_shed, tr_core) = (3, 1):", [r["p"] for r in rows if (r["tr_shed"], r["tr_core"]) == (3, 1)])
print("levels:", [(r["p"], r["level"], r["rings"], r["tr_shed"], r["tr_core"]) for r in rows if r["level"]])
json.dump(rows, open(os.path.join(OUT, "132_shed_composition_colour_trace.json"), "w"), indent=1, default=int)
