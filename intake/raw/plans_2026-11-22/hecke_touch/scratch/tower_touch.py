# Quick test (scratch, not a receipt): the touch on the icosian Iwasawa tower, from the record's saved spectra
# (plans_2026-11-21/hconv/scratch/tower_fill_spec_n.npy: icosian Eichler levels 3^n, pages 1..5, cusp eigenvalues
# x = lambda / (2 sqrt N) with the photon N + 1 removed, at (2), N = 4, and at the norm-11 prime, N = 11).
# Per page: the least ratio of the gap to the touch, (N + 1) - |lambda|, to (sqrt N - 1)^2 (TowerTouch.tower_cusp_below_touch:
# >= 1), the number of cusp eigenvalues at the Ramanujan edge |x| = 1 (where the ratio is exactly 1), and the gap ratio
# cosh(touch) = (N + 1)/(2 sqrt N) (TowerTouch.tower_contraction). Run: sage -python tower_touch.py
import math, os, numpy as np
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'plans_2026-11-21', 'hconv', 'scratch')
print("page | N=4: eig  least gap/(sqrtN-1)^2  #|x|=1 | N=11: eig  least gap/(sqrtN-1)^2  #|x|=1")
for n in range(1, 6):
    x2, x11 = np.load(os.path.join(D, f'tower_fill_spec_{n}.npy'), allow_pickle=True)
    row = [f"{n:>4} |"]
    for x, N in ((np.asarray(x2, float), 4), (np.asarray(x11, float), 11)):
        if len(x) == 0:
            row.append(f"{0:>9} {'-':>22} {'-':>7} |"); continue
        lam = 2 * math.sqrt(N) * np.abs(x)
        ratio = ((N + 1) - lam) / (math.sqrt(N) - 1) ** 2
        row.append(f"{len(x):>9} {ratio.min():>22.6f} {int(np.sum(np.abs(np.abs(x) - 1) < 1e-9)):>7} |")
    print(' '.join(row))
for N in (4, 11):
    t = math.log(N) / 2
    print(f"N = {N}: touch = {t:.6f}, cosh(touch) = {math.cosh(t):.6f}, (N+1)/(2 sqrt N) = {(N+1)/(2*math.sqrt(N)):.6f}, "
          f"(sqrt N - 1)^2 = {(math.sqrt(N)-1)**2:.6f}")
