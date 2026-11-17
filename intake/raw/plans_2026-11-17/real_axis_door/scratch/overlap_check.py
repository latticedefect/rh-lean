"""Quick test (scratch; no proposal, no receipt; float64). Run from the repository root:
  sage -python intake/raw/plans_2026-11-17/real_axis_door/scratch/overlap_check.py

On the stored even ground states of zeta (2026-11-12_door_ground_states, rung 1), with h = the kernel of xi cut smoothly
to the level's window (null_vector_check.py's cut):
  the overlap  cos = |int theta h| / sqrt(int theta^2 int h^2);
  the identity of LocalisedLimit.groundState_pairing in the Lean normalisation:  m int theta h = weilBInf h theta,
  with m the stored bottom eigenvalue: printed are m, weilBInf h theta / int theta h, and the pairing itself.
"""
import sys, os, json
import numpy as np
from numpy.polynomial import legendre as Lg
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import null_vector_check as nv          # prints its own lines first

rows = {}
for l in open("compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl"):
    r = json.loads(l)
    if r["rung"] == 1: rows[r["x"]] = r
print("\nlevel   bottom m (stored)   weilBInf h theta / int theta h   weilBInf h theta   overlap cos   h(edge of cut start)/h(0)")
for xs in ("1.5000", "2.0000", "2.5000", "3.0000", "3.5000", "4.0000"):
    r = rows[xs]; a = r["a"]; v = r["even"]["vec"][0]; m = float(r["even"]["mu"][0])
    co = np.zeros(2 * len(v) + 1)
    for i, t in enumerate(v): co[2 * i] = t
    theta = lambda w, a=a, co=co: np.where(np.abs(w) <= a, Lg.legval(np.clip(np.asarray(w, dtype=float) / a, -1, 1), co), 0.0)
    def h(u, b=a):
        t = np.clip((b - np.abs(u)) / (0.25 * b), 0.0, 1.0)
        return nv.Phi(u) * (t * t * (3 - 2 * t))
    W, WW = nv.gl(-a, a, 800)
    th, hh = theta(W), h(W)
    I = np.sum(WW * th * hh); n2 = np.sum(WW * th * th); h2 = np.sum(WW * hh * hh)
    # weilBInf h theta, parts as in null_vector_check.pairing with f = h (even) and the window function theta
    M0h, hhat = nv.data(h)
    M0t = np.sum(WW * th * np.exp(-W / 2))
    that = np.cos(np.outer(nv.TAU, W)) @ (WW * th)
    arch = np.sum(nv.WT * hhat * that * nv.K) / np.pi
    comb = 0.0
    for n in range(2, int(float(xs)) + 2):
        L = nv.mangoldt(n)
        if L == 0.0: continue
        comb += L / np.sqrt(n) * 2 * np.sum(WW * th * h(W + np.log(n)))
    B = 2 * M0h * M0t + arch - comb
    print(f"{xs}   {m:+.6e}       {B / I:+.6e}                  {B:+.3e}        {abs(I) / np.sqrt(n2 * h2):.6f}      {float(nv.Phi(0.75 * a) / nv.Phi(0.0)):.2e}   (int theta^2 = {n2:.6f})")
