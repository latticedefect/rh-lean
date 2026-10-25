"""What a mollified floor bin would buy.

Model = ceiling_constants.py (rescale-free design, primes averaged, supply h <= 37 ell / 7, small rows at z_c = 17/50,
Gram), with the detector floor moved to delta_f and split treatment:
  * floor bin, delta <= delta_f: ALL rows (R = 1), but with cross-row cancellation kappa_f (a mollifier plus
    orthogonality over the unselected rows); its exponent is E(delta_f, x, R = 1, kappa = kappa_f);
  * bins delta > delta_f: rows counted one by one (kappa = 1) with row count R(delta):
      'DH'     R = 1 - delta (density-hypothesis strength, best case)
      'OpenAI' OpenAI's balanced row count at their constants (alpha = 5/6, c_M = 1/2, c = 2/9).
"""
import itertools, numpy as np
def low_sigma(lx, ly, ell, z0, coeff, rescaled):        # as in ceiling_constants.py
    b, M = ly - lx, lx + ly
    ds = [ell * j / 8 for j in range(9)] if rescaled else [0.0]
    if rescaled and (lx < ell or ly < ell): return None
    if min(ly - d - 11 * b / 6 for d in ds) < 0: return None
    low = max(lx/2 + b/12 - d + max(0.0, (1 + coeff*ell - 2*M + d)/4)/2 for d in ds) + max(0.0, M - 1)/2
    return low + (1 - z0) - (0.5 - z0) * lx - z0 * ell
def E(d, x, R, lx, ly, ell, s0, z0, kappa):               # eq. common-high-exponent at d = h
    h = 1 + ell - lx
    return (1+d)/2*(1 - ly + ell) - s0 - z0*h - ell - d*ell/2 + x*d*ell + kappa*h*R + h*d/2
def R_openai(d, x, alpha=5/6, cM=0.5, c=2/9):
    if d >= alpha: return 1 - d
    a1 = 1 - 2*cM*x; s1 = 2 - 4*c*x; D = a1 + s1; P = a1*s1; J = (alpha - d)*D + d*P
    return 1 - d + (alpha - d)*d*P/(2*J)
def ok(lx, ly, ell, s0, df, kf, counts, z0=1/6):
    h = 1 + ell - lx
    if h*(17/50 - z0) >= ly/2 or 7*h/37 > ell: return False
    if max(E(df, x, 1.0, lx, ly, ell, s0, z0, kf) for x in (0.0, 0.5)) >= 0: return False
    for i in range(30):
        d = df + (5/6 - df)*(i + 1)/30
        for x in (0.0, 0.25, 0.5):
            R = 1 - d if counts == 'DH' else (max(0.0, 1 - counts * d) if isinstance(counts, float) else R_openai(d, x))
            if E(d, x, R, lx, ly, ell, s0, z0, 1.0) >= 0: return False
    return True
def best(df, kf, counts, N=40):
    grid = [i/N for i in range(0, 2*N + 1)]; b = None
    for lx, ly in itertools.product(grid, grid):
        if ly < lx: continue
        for k in range(0, 2*N + 1):
            ell = k/N; s0 = low_sigma(lx, ly, ell, 1/6, 1, False)
            if s0 is None or (b and s0 >= b[0]): continue
            if ok(lx, ly, ell, s0, df, kf, counts): b = (s0, lx, ly, ell, 1 + ell - lx)
    return b
import sys
if len(sys.argv) > 1 and sys.argv[1] == 'teeth':
    print('row counts R(delta) = 1 - c*delta from a family explicit formula (c = 1 is DH), floor at 1/50, no cancellation:')
    for c in (0.5, 1.0, 1.5, 2.0, 3.0, 5.0):
        b = best(1/50, 1.0, c)
        print(f'   c = {c:.1f}:  ceiling {b[0]:.4f}  (h = {b[4]:.3f})' if b else f'   c = {c}: none')
    sys.exit(0)
import sys
if len(sys.argv) == 1:
  for counts in ('OpenAI', 'DH'):
    print(f"bins above the floor counted with {counts} row counts:")
    for kf in (1.0, 5/6, 1/2):
        row = []
        for df in (1/50, 0.1, 0.2, 0.3, 0.4):
            b = best(df, kf, counts)
            row.append(f"{b[0]:.4f}" if b else " none ")
        print(f"   floor cancellation kappa_f = {kf:.3f}:  floor delta_f = 0.02, 0.1, 0.2, 0.3, 0.4 ->  " + "  ".join(row))
if len(sys.argv) > 1 and sys.argv[1] == 'both':
    print('floor cancellation kappa_f AND counts R = 1 - c*delta above the floor (best floor over 0.02..0.6):')
    for kf in (5/6, 1/2, 0.0):
        for c in (1.0, 2.0, 5.0):
            res = [(best(df, kf, c), df) for df in (1/50, 0.1, 0.2, 0.3, 0.4, 0.6)]
            res = [(b[0], df, b[4]) for b, df in res if b]
            m = min(res) if res else None
            print(f'   kappa_f = {kf:.3f}, c = {c:.0f}:  ceiling {m[0]:.4f} at floor {m[1]:.2f} (h = {m[2]:.3f})' if m else '   none')
