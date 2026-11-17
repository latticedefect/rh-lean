"""Quick test (scratch). Run from the repository root:
  /usr/bin/python3 -I intake/raw/plans_2026-11-16/hawking_page/scratch/ground_state_sign.py
Is the stored even ground state g(w) = sum_i v_i P_{2i}(w/a) of 2026-11-12_door_ground_states of one sign on [-a, a]?
(If it is, |T g(s)| <= T g(Re s): the transform is largest on the real axis.) 2001 points u = w/a in [0, 1] per level.
Reported per rung: levels, how many are of one sign, the worst min(g)/max(g) (after fixing the sign at the centre),
and where it is attained.
"""
import json
rows = [json.loads(l) for l in open("compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl")]
NP = 2001
for rung in (1, 2):
    rr = sorted((r for r in rows if r["rung"] == rung), key=lambda r: float(r["x"]))
    ok, worst = 0, (1.0, None, None)
    for r in rr:
        v = r["even"]["vec"][0]
        deg = 2 * len(v) - 2
        vals = []
        for j in range(NP):
            u = j / (NP - 1)
            p0, p1 = 1.0, u
            s = v[0]
            for k in range(1, deg):
                p0, p1 = p1, ((2 * k + 1) * u * p1 - k * p0) / (k + 1)
                if (k + 1) % 2 == 0:
                    s += v[(k + 1) // 2] * p1
            vals.append(s)
        sg = 1.0 if vals[0] > 0 else -1.0
        vals = [sg * t for t in vals]
        mn, mx = min(vals), max(vals)
        if mn >= 0:
            ok += 1
        if mn / mx < worst[0]:
            worst = (mn / mx, r["x"], vals.index(mn) / (NP - 1))
    print(f"rung {rung}: {len(rr)} levels, {ok} of one sign on the grid; worst min/max = {worst[0]:+.3e} at level {worst[1]}, u = {worst[2]:.4f}")
    for xs in (rr[0]["x"], rr[len(rr) // 2]["x"], rr[-1]["x"]):
        r = next(q for q in rr if q["x"] == xs); v = r["even"]["vec"][0]
        print(f"   level {xs}: {len(v)} coefficients, sum v_i = g(a) = {sum(v):+.3e}, last |v| = {abs(v[-1]):.1e}")
