# Zeros of R_j (constructed photon level j) in [0.05,1.5] x [0.5,16]: which die as j grows, which lock onto L(η₀).
import sys, time, math
sys.path.insert(0, '.')
import levels_core as K, mpmath as mp
from multiprocessing import Pool
XS = [0.05 + 0.05*i for i in range(30)]          # 0.05 .. 1.50
YS = [0.5 + 0.1*k for k in range(156)]            # 0.5 .. 16.0
LZ = [8.03973715568, 11.2492, 14.1347251, 15.7046]   # zeros of ζ·L(χ₋₃) on the line in range (L(χ₋₃): 8.04, 11.25, 15.70; ζ: 14.13)
def row(args):
    j, y = args
    return [complex(K.R(j, mp.mpc(x, y))) for x in XS]
def winding(a, b, c, d):
    tot = 0.0
    for u, v in ((a, b), (b, c), (c, d), (d, a)):
        dphi = math.atan2((v/u).imag, (v/u).real)
        tot += dphi
    return round(tot/(2*math.pi))
if __name__ == '__main__':
    js = [int(a) for a in sys.argv[1:]] or [1, 2, 3, 4, 6, 8, 12, 16, 32, 64]
    with Pool(14) as pool:
        for j in js:
            t0 = time.time()
            grid = pool.map(row, [(j, y) for y in YS])        # grid[k][i] = R_j(XS[i] + i YS[k])
            cells = []
            for k in range(len(YS)-1):
                for i in range(len(XS)-1):
                    w = winding(grid[k][i], grid[k][i+1], grid[k+1][i+1], grid[k+1][i])
                    if w != 0: cells.append((XS[i]+0.025, YS[k]+0.05, w))
            zeros = []
            for (x, y, w) in cells:
                try:
                    z = mp.findroot(lambda s: K.R(j, s), mp.mpc(x, y), tol=1e-14)
                    zeros.append((float(z.real), float(z.imag), w))
                except Exception as e:
                    zeros.append((x, y, w))
            off = [z for z in zeros if z[0] > 0.55]
            near = [z for z in zeros if z[0] <= 0.55]
            print(f"j={j:4d}  ({time.time()-t0:5.0f}s)  zeros in box: {len(zeros)}   with Re>0.55: {len(off)}", flush=True)
            for (x, y, w) in sorted(zeros, key=lambda z: z[1]):
                dL = min(abs(y - g) for g in LZ)
                tag = "OFF-LINE (Re>0.55)" if x > 0.55 else ""
                print(f"     {x:8.5f} + {y:8.5f} i   wind {w:+d}   |Re-½|={abs(x-0.5):.2e}   dist to L-zero height {dL:.3f}  {tag}", flush=True)
