"""Quick test (not a receipt): the switch at capacity = density, resolved finely — is it a half step?

Tom, 2026-11-19: "or half step" (after capacity.py: the price 2πρ below capacity, near 0 above, and 2.553 ≈ half of 5.027 at
ρ = 0.8 exactly at c = 1). Same setup as capacity.py; c from 0.96 to 1.04, and the basis enlarged (J ∝ 150·a/π) so the edge is
resolved; the ratio of the minimum to the plateau 2πρ.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/capacity_edge.py
"""
import math, sys, os, time
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import capacity as cp   # noqa  (its own table is not rerun: guarded below)

for rho in (0.3, 0.5):
    plateau = 2 * math.pi * rho
    for c in (0.96, 0.98, 0.99, 1.0, 1.01, 1.02, 1.04):
        x = math.exp(2 * math.pi * rho * c)
        mp.mp.dps = 80
        J = int(math.ceil(150 * math.log(x) / 2 / math.pi)) + 10
        t0 = time.time()
        lv = cp.lam_min(mp.mpf(x), mp.mpf(rho), J)
        print(f'rho {rho}: c {c:5.3f} (x {x:7.3f}, J {J}): min {float(lv):.4e}, min / 2 pi rho = {float(lv) / plateau:.4f}  ({time.time()-t0:.0f}s)', flush=True)
