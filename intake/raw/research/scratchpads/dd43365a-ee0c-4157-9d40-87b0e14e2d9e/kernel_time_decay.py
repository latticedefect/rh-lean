import numpy as np
exec(open('kernel_time.py').read().split("def inertia")[0])
xs = np.linspace(1.0, 2.0, 32)
for T in [0.02, 0.1, 1.0, 5.0]:
    M = np.array([[Kt(T,x,y) for y in xs] for x in xs]); M=(M+M.T)/2
    ev = np.linalg.eigvalsh(M)[::-1]; s = abs(ev).max(); pos = ev[ev>0]
    tail = [ (pos[r:].sum()/s) for r in range(0,8) ]
    print(f"T={T:5.2f} positive eigs/|max|: " + " ".join(f"{e/s:.1e}" for e in pos[:8]) +
          " | positive mass beyond top-r, r=0..7: " + " ".join(f"{t:.1e}" for t in tail), flush=True)
