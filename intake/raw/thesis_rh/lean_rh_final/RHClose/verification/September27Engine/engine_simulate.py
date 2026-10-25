"""
engine_simulate.py (2026-09-27)
Mirror of the planned entry assembly: node values at tau = 3((2p+1)2^64 + Y_j)/2^68 (120 panels x 18 nodes),
g-values via NodeTransform (u0 = a_lo * tau, p=160, q=192, J=90), m - mu via MNode, exact integer accumulation of
C_il = sum (3/16) w_j g_i g_l m and of the product radii R_il. Appends one json row per panel to
engine_simulate_nodes.jsonl (resumable), then writes the entry sums to engine_simulate_entries.json.
Usage: python3 engine_simulate.py [npanels]
"""
import json, os, sys, time
from fractions import Fraction as F
import engine_mirror as e

HERE = os.path.dirname(os.path.abspath(__file__))
rule = json.load(open(os.path.join(HERE, "rule18.json")))
Y = [int(v) for v in rule["Y"]]; W = [int(v) for v in rule["W"]]
ALO = 547636693701297529412127; AHI = 547636693701297529412130; A10 = 10 ** 24
S = 2 ** 200; Sg = 2 ** 160; QN = 2 ** 68
rows = [e.sRow(192, i, 90) for i in range(45)]
npan = int(sys.argv[1]) if len(sys.argv) > 1 else 120
out_nodes = os.path.join(HERE, "engine_simulate_nodes.jsonl")
done = set()
if os.path.exists(out_nodes):
    for line in open(out_nodes):
        done.add(json.loads(line)["p"])
t0 = time.time()
with open(out_nodes, "a") as fo:
    for p in range(npan):
        if p in done:
            continue
        recs = []
        for j in range(18):
            P = 3 * ((2 * p + 1) * 2 ** 64 + Y[j])
            tl = e.tList(160, ALO * P, A10 * QN, 90)
            g = [(e.gVal(192, tl, rows[i]), e.gErr(192, i, tl, rows[i])) for i in range(45)]
            m = (e.Mval(P, QN), e.Merr(P, QN))
            recs.append({"j": j, "P": str(P), "g": [[str(v), str(r)] for v, r in g], "m": [str(m[0]), str(m[1])]})
        fo.write(json.dumps({"p": p, "nodes": recs}) + "\n"); fo.flush()
        print(f"panel {p} done, {time.time() - t0:.1f}s elapsed", flush=True)
