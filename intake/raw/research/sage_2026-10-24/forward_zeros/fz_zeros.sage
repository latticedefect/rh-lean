# Task 2 (part a): zeros of Lambda_p(s) (= zeros of Sp(s) for Re s > 0) for rows eta (= eta-bar) and triv.
# Usage: OPENBLAS_NUM_THREADS=1 sage fz_zeros.sage p NCPU      -> zeros_<p>.json, grid_<p>.npz, zeros_<p>.log
# Method: the rotated split Mellin integral of fz_common.QR (rows_afe.sage's exact split with complex split point
# A e^{i alpha}), float64, Gauss-Legendre in u = log r. Bands in t of width 5 (alpha = pi/2 - min(pi/2, 8/t_top)).
# Grid: sigma = -0.993 + 0.02 a (a = 0..199, covers [-1, 3]), t = 0.011 + 0.02 b (b = 0..2015, covers (0, 40.3]);
# the grid lines avoid Re s = 1/2 and 1. Zeros: per-cell discrete argument principle on the grid, Newton refinement
# (analytic Lambda'), dedup; checks: band-overlap rows (alpha-independence), A = 1.3 vs A = 1 on a subgrid,
# mpmath incomplete-Gamma split (real A = 1, adaptive dps) at 6 points, independent winding on the boundary of
# [0.001, 1.999] x [0.001, 40] and of the extended box with step 0.004.
import sys, os, json, math, time, cmath
sys.path.insert(0, os.getcwd())
import numpy as np
from fz_common import *
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
T0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - T0), *a)
SIG = -0.993 + 0.02 * np.arange(200)
TT = 0.011 + 0.02 * np.arange(2016)
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.32)]
ROWS_ = ("eta", "triv")
DATA = {r: load(p, r) for r in ROWS_}

def band_of(t):
    for k, (a, b) in enumerate(BANDS):
        if a <= t < b: return k
    return len(BANDS) - 1

@parallel(ncpus=NCPU)
def band_grid(row, k, A):
    d = DATA[row]; a, b = BANDS[k]
    q = QR(d, band_alpha(b), A=A)
    idx = np.nonzero((TT >= a) & (TT < b))[0]
    idx = np.arange(idx[0], min(idx[-1] + 2, len(TT)))      # one overlap row into the next band
    if A != 1.0:
        idx = idx[::25]; sig = SIG[::10]
    else:
        sig = SIG
    return idx.tolist(), q.lam_grid(sig, TT[idx]), q.nodes

@parallel(ncpus=NCPU)
def mp_point(row, sre, sim):
    return lam_mp(DATA[row], complex(sre, sim))

QRS = {}
def qr(row, k):
    if (row, k) not in QRS:
        QRS[(row, k)] = QR(DATA[row], band_alpha(BANDS[k][1]))
    return QRS[(row, k)]

def lam_pt(row, s):
    return qr(row, band_of(s.imag)).lam([s])[0]

def newton(row, s0, maxit=60):
    s = complex(s0)
    for it in range(maxit):
        q = qr(row, band_of(max(s.imag, 0.0)))
        L, Ld = q.lam_d([s]); L = L[0]; Ld = Ld[0]
        step = L / Ld
        if abs(step) > 0.05: step *= 0.05 / abs(step)
        s -= step
        if abs(step) < 1e-14 * max(1, abs(s)): return s, it, abs(L / Ld)
    return s, maxit, abs(step)

def boundary_winding(row, x0, x1, y0, y1, h):
    def seg(a, b):
        m = max(2, int(math.ceil(abs(b - a) / h)))
        return [a + (b - a) * j / m for j in range(m)]
    path = [complex(x, y0) for x in seg(x0, x1)] + [complex(x1, y) for y in seg(y0, y1)] + \
           [complex(x, y1) for x in seg(x1, x0)] + [complex(x0, y) for y in seg(y1, y0)]
    path.append(path[0])
    vals = np.zeros(len(path), dtype=complex)
    pts = np.array(path)
    for k in range(len(BANDS)):
        m = np.array([band_of(z.imag) == k for z in path])
        if m.any(): vals[m] = qr(row, k).lam(pts[m])
    steps = np.angle(vals[1:] / vals[:-1])
    return float(np.sum(steps) / (2 * math.pi)), float(np.max(np.abs(steps)))

out = {"p": p, "SIG": [float(SIG[0]), 0.02, len(SIG)], "TT": [float(TT[0]), 0.02, len(TT)], "bands": BANDS}
grids = {}
for row in ROWS_:
    d = DATA[row]
    G = np.full((len(SIG), len(TT)), np.nan + 0j)
    overlap = []
    jobs = [(row, k, 1.0) for k in range(len(BANDS))]
    nodes = {}
    for (args, kw), (idx, V, nn) in band_grid(jobs):
        k = args[1]; nodes[k] = nn
        last = idx[-1]
        if k < len(BANDS) - 1:
            overlap.append((k, last, V[:, -1]))
            idx = idx[:-1]; V = V[:, :-1]
        G[:, idx] = V
    # alpha-independence on overlap rows
    aerr = []
    for (k, j, v) in overlap:
        aerr.append(float(np.max(np.abs(v / G[:, j] - 1))))
    log("row %s: grid done (%d x %d); QR nodes per band %s; alpha-independence on the 7 band-overlap rows (t = %s): max rel %s"
        % (row, len(SIG), len(TT), [nodes[k] for k in sorted(nodes)], ["%.3f" % TT[j] for (k, j, v) in overlap], ["%.1e" % e for e in aerr]))
    # A-independence
    Aerr = []
    for (args, kw), (idx, V, nn) in band_grid([(row, k, 1.3) for k in range(len(BANDS))]):
        ref = G[::10][:, idx]
        Aerr.append(float(np.nanmax(np.abs(V / ref - 1))))
    log("row %s: A-independence (A = 1.3 vs 1, every 10th sigma x 25th t, per band): %s" % (row, ["%.1e" % e for e in Aerr]))
    # mpmath exact split at test points
    tp = [(0.55, 0.0), (0.8, 3.0), (1.3, 7.0), (0.5, 14.3), (1.0, 27.7), (0.25, 39.9)]
    mperr = []
    for (args, kw), v in mp_point([(row, a, b) for (a, b) in tp]):
        s = complex(args[1], args[2]); w = lam_pt(row, s)
        mperr.append((args[1], args[2], float(abs(w / v - 1))))
    log("row %s: QR vs mpmath incomplete-Gamma split (real A=1): %s" % (row, ["%.2f+%.1fi:%.1e" % e for e in sorted(mperr)]))
    grids[row] = G
    # cell windings
    dS = np.angle(G[1:, :] / G[:-1, :])      # sigma edges
    dT = np.angle(G[:, 1:] / G[:, :-1])      # t edges
    W = (dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi)
    Wr = np.rint(W)
    nonint = float(np.max(np.abs(W - Wr)))
    maxstep = float(max(np.max(np.abs(dS)), np.max(np.abs(dT))))
    cells = np.argwhere(Wr != 0)
    log("row %s: cell windings: %d cells nonzero, total %d; max |W - round W| %.1e; max phase step %.3f rad"
        % (row, len(cells), int(Wr.sum()), nonint, maxstep))
    zeros = []
    for (a, b) in cells:
        s0 = complex(SIG[a] + 0.01, TT[b] + 0.01)
        z, it, res = newton(row, s0)
        inside = (SIG[a] - 1e-9 <= z.real <= SIG[a + 1] + 1e-9) and (TT[b] - 1e-9 <= z.imag <= TT[b + 1] + 1e-9)
        if not inside:   # retry from the corners
            for (dx, dy) in ((0.003, 0.003), (0.017, 0.003), (0.003, 0.017), (0.017, 0.017)):
                z2, it2, res2 = newton(row, complex(SIG[a] + dx, TT[b] + dy))
                if (SIG[a] - 1e-9 <= z2.real <= SIG[a + 1] + 1e-9) and (TT[b] - 1e-9 <= z2.imag <= TT[b + 1] + 1e-9):
                    z, it, res, inside = z2, it2, res2, True; break
        zeros.append(dict(re=z.real, im=z.imag, mult=int(Wr[a, b]), cell=[int(a), int(b)], inside_cell=bool(inside),
                          newton_it=it, step=float(res), absLam=float(abs(lam_pt(row, z)))))
    bad = [z for z in zeros if not z["inside_cell"]]
    # dedupe
    zs = sorted(zeros, key=lambda z: (z["im"], z["re"]))
    log("row %s: %d zeros refined (%d not inside their cell), multiplicities %s" % (row, len(zs), len(bad), sorted(set(z["mult"] for z in zs))))
    # real-axis sign changes of Lambda on [-1, 3]
    xr = np.linspace(-0.999, 2.999, 4001)
    vr = qr(row, 0).lam(xr + 0j)
    rz = [float(xr[i]) for i in np.nonzero(np.sign(vr.real[1:]) != np.sign(vr.real[:-1]))[0]]
    log("row %s: max |Im Lambda|/|Lambda| on the real axis %.1e; real-axis sign changes on [-1, 3]: %s" % (
        row, float(np.max(np.abs(vr.imag) / np.abs(vr))), rz))
    # independent boundary windings
    w1 = boundary_winding(row, 0.001, 1.999, 0.001, 40.0, 0.004)
    w2 = boundary_winding(row, float(SIG[0]), float(SIG[-1]), float(TT[0]), float(TT[-1]), 0.004)
    inrect = [z for z in zs if 0.001 < z["re"] < 1.999 and 0.001 < z["im"] <= 40.0]
    log("row %s: boundary winding of [0.001,1.999]x[0.001,40]: %.4f (max step %.3f), zeros found inside: %d" % (
        row, w1[0], w1[1], sum(z["mult"] for z in inrect)))
    log("row %s: boundary winding of the grid box [%.3f,%.3f]x[%.3f,%.3f]: %.4f (max step %.3f), zeros found: %d" % (
        row, SIG[0], SIG[-1], TT[0], TT[-1], w2[0], w2[1], sum(z["mult"] for z in zs)))
    out[row] = dict(zeros=zs, alpha_overlap_err=aerr, A_indep_err=Aerr, mp_err=mperr, cell_nonint=nonint, max_phase_step=maxstep,
                    real_axis_sign_changes=rz, winding_rect=w1, winding_box=w2, n_rect=sum(z["mult"] for z in inrect))
    for z in zs:
        log("   zero %s: %.12f + %.12f i  (mult %d, |Lambda| %.1e, newton step %.1e)" % (row, z["re"], z["im"], z["mult"], z["absLam"], z["step"]))
json.dump(out, open("zeros_%d.json" % p, "w"), indent=1, default=float)
np.savez_compressed("grid_%d.npz" % p, SIG=SIG, TT=TT, **{"Lam_" + r: grids[r] for r in grids})
log("done")
