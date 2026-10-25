"""Exact rational geometry at which the probe's constraint system holds at sigma0 = 3/4 with both teeth inputs:
floor bin at delta_f with cross-row cancellation kappa_f = 1/2, bins above with R = max(0, 1 - c*delta), c = 2."""
from fractions import Fraction as F
import itertools
z0 = F(1, 6); s0 = F(3, 4); kf = F(1, 2); c = F(2)
def E(d, x, R, lx, ly, ell, kap):
    h = 1 + ell - lx
    return (1 + d)/2*(1 - ly + ell) - s0 - z0*h - ell - d*ell/2 + x*d*ell + kap*h*R + h*d/2
def low(lx, ly, ell):
    b, M = ly - lx, lx + ly
    return lx/2 + b/12 + max(F(0), (1 + ell - 2*M)/4)/2 + max(F(0), M - 1)/2 + (1 - z0) - (F(1,2) - z0)*lx - z0*ell
def ok(lx, ly, ell, df, margin):
    b = ly - lx; h = 1 + ell - lx
    if b < 0 or ly - 11*b/6 < 0 or h*(F(17,50) - z0) >= ly/2 or 7*h/37 > ell: return False
    if low(lx, ly, ell) > s0 - margin: return False
    # E is affine in x and piecewise affine in d (kink at d = 1/c): check corners of each piece
    if max(E(df, x, F(1), lx, ly, ell, kf) for x in (F(0), F(1,2))) > -margin: return False
    ds = sorted({df, min(max(df, 1/c), F(5,6)), F(5,6)})
    for d in ds:
        R = max(F(0), 1 - c*d)
        if max(E(d, x, R, lx, ly, ell, F(1)) for x in (F(0), F(1,2))) > -margin: return False
    return True
found = None
for N in (24, 48):
    for i, j, k in itertools.product(range(0, 2*N+1), repeat=3):
        lx, ly, ell = F(i, N), F(j, N), F(k, N)
        for df in (F(1,5), F(1,4), F(1,10)):
            if ok(lx, ly, ell, df, F(1, 1000)):
                found = (lx, ly, ell, df); break
        if found: break
    if found: break
print("point:", found)
if found:
    lx, ly, ell, df = found; h = 1 + ell - lx
    print("h =", h, " low side =", low(lx, ly, ell), " floor E max =",
          max(E(df, x, F(1), lx, ly, ell, kf) for x in (F(0), F(1,2))))
