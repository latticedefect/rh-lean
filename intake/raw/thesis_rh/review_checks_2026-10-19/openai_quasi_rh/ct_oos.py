import json, numpy as np
def load(fn):
    d = json.load(open(fn)); P = np.array(d["P"], float)
    TH = np.array([np.arccos(np.clip(np.array(ap) / (2 * np.sqrt(P)), -1, 1)) for _, ap in d["fams"]])
    return P, np.array(d["KS"]), np.floor(3 * TH / np.pi).astype(int) % 3, [nm for nm, _ in d["fams"]]
P1, K1, S1, names = load("ct_data.json")
P2, K2, S2, _ = load("ct_data_oos.json")
best = max(((((s * S1[i] + c) % 3 == K1).mean(), i, s, c) for i in range(len(S1)) for s in (1, -1) for c in range(3)))
r, i, s, c = best
oos = ((s * S2[i] + c) % 3 == K2).mean()
n2 = len(K2); se = np.sqrt((1/3) * (2/3) / n2)
print(f"in-sample (p<1500, n={len(K1)}): best = form #{i} (field degree {names[i]}), relabel s={s:+d} c={c}: {r:.3f}")
print(f"out-of-sample (1500<p<4000, n={n2}): same rule matches {oos:.3f}; chance 0.333 +- {se:.3f}  (z = {(oos - 1/3)/se:+.2f})")
print("per-form in-sample best match (sorted):", sorted(round(max((((s*S1[j]+c)%3==K1).mean() for s in (1,-1) for c in range(3))), 3) for j in range(len(S1))))
