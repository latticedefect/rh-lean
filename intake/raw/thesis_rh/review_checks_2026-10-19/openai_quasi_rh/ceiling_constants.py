"""Which structural constant caps OpenAI's architecture near 0.86?

Model = combined_lp.py (low side: paper's row moments, Gram sieve, rescaled compensation; high side:
eq. common-high-exponent at d = h) with four structural constants made free:
  z0    theta gain per unit row length (pole of zeta_F(6z); 1/6 for the cubic theta)
        low side: C(s) = s - (1 - z0) + (1/2 - z0) l_x + z0 ell   (paper: s - 5/6 + l_x/3 + ell/6)
        high side: the -h/6 in E is -z0 h
  kappa cross-row cost: the bin contributes U^{kappa R} rows' worth (kappa = 1: rows bounded one by one;
        kappa = 1/2: square-root cancellation across rows)
  R     row count; best case R = 1 - delta (density hypothesis); at delta -> 0 it is forced to 1
  tmax  the m <= 1/2 reflection cap enters only through R (t <= 1 + m); at R = 1 - delta it is inert
Floor bin: a in (1/2, 51/100] is bounded with R = 1 (all rows), i.e. delta = 1/50 with R = 1.
"""
import itertools
def low_sigma(lx, ly, ell, z0, coeff, rescaled):
    b, M = ly - lx, lx + ly
    ds = [ell * j / 8 for j in range(9)] if rescaled else [0.0]
    if rescaled and (lx < ell or ly < ell): return None
    if min(ly - d - 11 * b / 6 for d in ds) < 0: return None
    low = max(lx/2 + b/12 - d + max(0.0, (1 + coeff*ell - 2*M + d)/4)/2 for d in ds) + max(0.0, M - 1)/2
    return low + (1 - z0) - (0.5 - z0) * lx - z0 * ell
def E(d, x, R, lx, ly, ell, s0, z0, kappa):
    h = 1 + ell - lx
    return (1+d)/2*(1 - ly + ell) - s0 - z0*h - ell - d*ell/2 + x*d*ell + kappa*h*R + h*d/2
SUPPLY = 7/37   # prime supply: rows up to Z^h need slot length >= (7/37) h  (physical_slot_widths, d <= 37 ell / 7)
def high_ok(lx, ly, ell, s0, z0, kappa, floor=True, central=False):
    h = 1 + ell - lx
    if h * (17/50 - z0) >= ly / 2: return False
    if central and h >= s0: return False          # the old (mistaken) reading, kept for comparison
    if SUPPLY * h > ell: return False
    if floor and max(E(1/50, x, 1.0, lx, ly, ell, s0, z0, kappa) for x in (0.0, 0.5)) >= 0: return False
    for i in range(41):
        d = 1/50 + (5/6 - 1/50) * i / 40
        for x in (0.0, 0.25, 0.5):
            if E(d, x, 1 - d, lx, ly, ell, s0, z0, kappa) >= 0: return False
    return True
def ceiling(z0, kappa, coeff=3, resc=True, floor=True, N=48, central=False):
    grid = [i / N for i in range(0, 2 * N + 1)]
    best = None
    for lx, ly in itertools.product(grid, grid):
        if ly < lx: continue
        for k in range(0, 2 * N + 1):
            ell = k / N
            s0 = low_sigma(lx, ly, ell, z0, coeff, resc)
            if s0 is None or (best and s0 >= best[0]): continue
            if high_ok(lx, ly, ell, s0, z0, kappa, floor, central): best = (s0, lx, ly, ell, 1 + ell - lx)
    return best
designs = [("current design", 3, True), ("primes averaged in marked moment", 1, True),
           ("primes averaged, no rescaled term", 1, False)]
print("old model (h < sigma0), current design, z0=1/6, k=1:", ceiling(1/6, 1.0, central=True)[0])
print("ceiling sigma0 (h at the optimum), density-hypothesis counts, floor bin at 51/100, supply h <= 37 ell/7")
print(f"{'design':36s} {'z0=1/6,k=1':>15s} {'z0=1/6,k=1/2':>15s} {'z0=1/6,k=0':>15s} {'z0=1/4,k=1':>15s}")
for name, coeff, resc in designs:
    row = []
    for z0, kappa in [(1/6, 1.0), (1/6, 0.5), (1/6, 0.0), (1/4, 1.0)]:
        b = ceiling(z0, kappa, coeff, resc)
        row.append(f"{b[0]:.4f} (h={b[4]:.2f})" if b else "none")
    print(f"{name:36s} " + " ".join(f"{r:>15s}" for r in row))
print("\nrescale-free design, z0 = 1/6, kappa sweep (5/6 = Patterson bias of cubic Gauss sums):")
for kappa in (1.0, 5/6, 2/3, 1/2, 0.0):
    b = ceiling(1/6, kappa, 1, False)
    print(f"  kappa = {kappa:.3f}: ceiling {b[0]:.4f}  (l_x={b[1]:.3f}, l_y={b[2]:.3f}, ell={b[3]:.3f}, h={b[4]:.3f})")
print("floor bin moved toward 1/2 (delta_floor -> 0), rescale-free, kappa = 1:")
