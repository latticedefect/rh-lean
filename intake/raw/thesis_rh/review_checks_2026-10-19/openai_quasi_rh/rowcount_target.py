"""Scale the row-count excess R_* - (1 - delta) by lam in [0,1]; find the lowest boundary per lam."""
import sys
src = open(sys.argv[1]).read().split("# 1. Reproduce")[0]; ns = {}; exec(compile(src, "pb", "exec"), ns)
geometry, ALPHA = ns["geometry"], ns["ALPHA"]

def min_cert(lx, b, lam, nd=160, nx=20):
    ly, ell, h, s0 = geometry(lx, b)
    best = 1e9
    for i in range(nd + 1):
        d = 1/50 + (ALPHA - 1/50) * i / nd
        for j in range(nx + 1):
            x = 0.5 * j / nx
            D = 3 - 17*x/9; P = (2 - 8*x/9)*(1 - x); J = (ALPHA - d)*D + d*P
            R = 1 - d + lam * (ALPHA - d)*d*P/(2*J)
            E = -1 + lx/2 - b/12 + x*d*ell + h*R + d*(3 - 4*lx - 2*b)/2
            best = min(best, -E)
    return best

def ok(lx, b, lam):
    ly, ell, h, s0 = geometry(lx, b)
    if b <= 0 or ell <= 0 or ly - ell - 11*b/6 < 0 or lx - ell < 0: return False
    if h*(17/50 - 1/6) >= ly/2 or h >= s0: return False
    return min_cert(lx, b, lam) > 0

for lam in [1.0, 0.9, 0.75, 0.5, 0.25, 0.0]:
    best = None
    for k in range(0, 121):
        ell = 1/6 + 0.25 * k / 120          # sigma0 = 11/12 - ell/4, scan upward in ell
        found = False
        for m in range(1, 80):
            b = 0.25 * m / 80
            lx = (1 - ell - b) / 2
            if lx > 0 and ok(lx, b, lam):
                found = True; break
        if found: best = (ell, 11/12 - ell/4, b)
        else: break
    print(f"row-count excess x{lam:.2f}: lowest boundary {best[1]:.4f} (ell={best[0]:.4f})" if best else f"x{lam:.2f}: none")
