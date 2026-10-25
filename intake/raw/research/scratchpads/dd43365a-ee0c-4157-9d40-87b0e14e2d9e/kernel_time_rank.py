# Over-time exceptional kernel: how much POSITIVE spectral mass lies outside the top r positive directions?
# (A photon payment of rank r covers the top r; the rest must be absorbed by the cusp bound.)
import numpy as np
exec(open('kernel_time.py').read().split("def inertia")[0])   # reuse U, W0, Kt, xs
for T in [0.005, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0]:
    M = np.array([[Kt(T,x,y) for y in xs] for x in xs]); M=(M+M.T)/2
    ev = np.linalg.eigvalsh(M)[::-1]; pos = ev[ev>0]; tot = pos.sum() if len(pos) else 0.0
    scale = abs(ev).max()
    r1 = (tot-pos[:1].sum())/scale if len(pos) else 0; r2 = (tot-pos[:2].sum())/scale if len(pos) else 0
    print(f"T={T:6.3f}  top eig/|max|={ev[0]/scale: .3f}  positive mass beyond top-1: {r1:.2e}  beyond top-2: {r2:.2e}  (relative to |max eig|)", flush=True)
