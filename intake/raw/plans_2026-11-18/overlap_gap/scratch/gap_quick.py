"""Quick test (2026-11-18): the gap above the bottom of the level form, from stored eigenvalues.
Reads compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl (zeta, rung 1; Q(i), rung 2: the four lowest even
eigenvalues mu at each level) and compute/receipts/2026-11-17_edge_state_control/data/summary.jsonl (zK, K = Q(sqrt -5)),
with the overlaps of the cut kernel with zK's four lowest even states copied from the table of
compute/receipts/2026-11-17_kernel_null_overlap/RESULTS.md. Run from the repository root: /usr/bin/python3 -I <this file>.
"""
import json
rows = [json.loads(l) for l in open('compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl') if l.strip()]
for rung, name in ((1, 'zeta'), (2, 'Q(i)')):
    rr = sorted([r for r in rows if r['rung'] == rung], key=lambda r: float(r['x']))
    print(f"{name}: x | mu0 (bottom) | mu1 | mu2 | mu3 | gap mu1-mu0 | gap/|mu0|")
    step = max(1, len(rr) // 9)
    for r in rr[::step] + [rr[-1]]:
        mu = [float(v) for v in r['even']['mu']]
        g = mu[1] - mu[0]
        print(f"  {float(r['x']):7.3f} | " + " | ".join(f"{m:10.3e}" for m in mu) + f" | {g:10.3e} | {g/abs(mu[0]):10.1f}")
ov = {2: [0.9795, 0.1189, 0.03102, 0.07543], 3: [0.9857, 0.0777, 0.07412, 0.01798], 4: [0.9715, 0.1348, 0.07701, 0.09213],
      5: [0.9725, 0.136, 0.08777, 0.09525], 6: [0.9729, 0.08573, 0.1394, 0.06507], 8: [0.9637, 0.106, 0.1796, 0.09813],
      10: [0.9418, 0.2439, 0.1301, 0.01791], 12: [0.9414, 0.252, 0.1062, 0.07353], 14: [0.9592, 0.1792, 0.009779, 0.09845],
      16: [0.9731, 0.1014, 0.02731, 0.0721], 18: [0.9817, 0.0443, 0.01259, 0.001819], 20: [0.9879, 0.02904, 0.01679, 0.004537]}
srows = [json.loads(l) for l in open('compute/receipts/2026-11-17_edge_state_control/data/summary.jsonl') if l.strip()]
zk = {float(r['x']): r for r in srows if r['key'] == 'zK'}
print("zK: x | mu0..mu3 | lower bound on W(u), u the unit cut kernel | gap mu1-mu0 | (lower bound - mu0)/gap")
for x, c in ov.items():
    mu = [float(v) for v in zk[float(x)]['even_mu'][:4]]
    rest = max(0.0, 1 - sum(ci * ci for ci in c))
    lb = sum(m * ci * ci for m, ci in zip(mu, c)) + mu[3] * rest
    g = mu[1] - mu[0]
    print(f"  {x:3d} | " + " ".join(f"{m:9.3e}" for m in mu) + f" | {lb:9.3e} | {g:9.3e} | {(lb - mu[0]) / g:6.3f}")
