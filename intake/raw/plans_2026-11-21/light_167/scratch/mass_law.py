# Quick test (Tom 2026-11-21: "h(-p) is 11, rememebr remiain -1/12 there you go"): the photon's share of the CM vector is
# h(-p)^2 / ((p-1)/12) out of about 2h(-p), the Eichler mass (p-1)/12 = -(p-1) zeta(-1); so the share left after the photon
# cancels should be about 1 - 6 h(-p)/p = 1 - 6 L(1, chi_{-p}) / (pi sqrt p). Reads gross_points.out and golden_share.out.
# Usage (repo root): python3 -I intake/raw/plans_2026-11-21/light_167/scratch/mass_law.py
import os
d = os.path.dirname(os.path.abspath(__file__))
rows = {}
for line in open(os.path.join(d, 'gross_points.out')):
    t = line.split()
    if t and t[0].isdigit(): rows[int(t[0])] = (int(t[1]), float(t[5]))
for line in open(os.path.join(d, 'golden_share.out')):
    t = line.split()
    if t and t[0] in ('golden', 'control'): rows[int(t[1])] = (int(t[3]), float(t[6]))
print('p h(-p) share 1-6h/p diff')
worst = 0
for p in sorted(rows):
    h, s = rows[p]; pred = 1 - 6 * h / p
    print(p, h, s, round(pred, 4), round(s - pred, 4)); 
    if p >= 100: worst = max(worst, abs(s - pred))
print('levels:', len(rows), ' largest |share - (1 - 6h/p)| for p >= 100:', round(worst, 4))
