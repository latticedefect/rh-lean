"""Quick test, not a receipt: sign of (log Phi)''' and value of (log Phi)'' on (0, 3] (Phi = RH.Thesis.Polya.Phi),
the necessary condition of the Curie-Weiss-Rademacher representation (NOTES.md, candidate C4)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import mpmath as mp, sampled_polya as SP
mp.mp.dps = 80
f = lambda u: mp.log(SP.Phi(mp, u))
mx3 = None
for i in range(1, 61):
    u = mp.mpf(i) / 20
    d2 = mp.diff(f, u, 2); d3 = mp.diff(f, u, 3)
    if i % 6 == 0: print(f"u={float(u):.2f} (logPhi)''={float(d2):.6g} (logPhi)'''={float(d3):.6g}")
    mx3 = d3 if mx3 is None else max(mx3, d3)
print("max (logPhi)''' on (0,3]:", float(mx3))
