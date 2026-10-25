# hb_region, step 1: the Fricke pair Lambda_S, Lambda_D of the eta row (and the trivial row as control) on the grid.
# Usage: OPENBLAS_NUM_THREADS=1 sage hb_grid.sage p NCPU     -> hbgrid_<p>.npz, hbgrid_<p>.json, hbgrid_<p>.log
#
# Lambda_S(s) = completed function with S main and D dual, Lambda_D(s) = the same with D main and S dual
# (CMStrip.completed S D / completed D S up to the sign convention of D, which does not change moduli).
# Both are evaluated by ../forward_zeros/fz_common.QR (rows_afe.sage's exact split Mellin integral, complex split point
# A e^{i alpha}, Gauss-Legendre in log r), Lambda_S with A = 1 on the row as stored, Lambda_D with A = 1.3 on the
# swapped row (S <-> D; Fricke for the swapped row is theta_D(1/y) = +y^2 theta_S(y), the same KAPPA = +1), so the
# two are independent quadratures (different split point, different nodes).
# Grids: t = 0.05 k, k = 1..800 (t in (0, 40]); Lambda_S on sigma = -1.00 + 0.01 a (a = 0..400, [-1, 3]);
# Lambda_D on sigma = 0.50 + 0.01 a (a = 0..250, [0.5, 3]). Bands of height 5, alpha = pi/2 - min(pi/2, 8/t_top).
# Gates: (i) Lambda_S(s) = Lambda_D(2 - s) on the whole overlap, written as Lambda_S(sigma + it) =
# conj Lambda_D(2 - sigma + it) (real coefficients), sigma in [-1, 1.5]; (ii) the same identity without conjugation,
# Lambda_D(2 - s) at Im < 0 by the real-A incomplete-Gamma split in mpmath (fz_common.lam_mp on the swapped row) at 8
# points; (iii) alpha-independence on the band-boundary rows. Line data: Lambda_S, Lambda_S' on sigma = 1,
# t = 0.001 k (k = 1..40000) for the derivative criterion Re(Lambda_S'/Lambda_S)(1 + it) > 0.
import sys, os, json, math, time
HERE = os.getcwd()
FZ = os.path.join(HERE, "..", "forward_zeros")
sys.path.insert(0, FZ)
import numpy as np
from fz_common import *
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
T0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - T0), *a)

TT = 0.05 * np.arange(1, 801)
SIGS = np.round(-1.0 + 0.01 * np.arange(401), 10)
SIGD = np.round(0.5 + 0.01 * np.arange(251), 10)
TL = 0.001 * np.arange(1, 40001)
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.0)]
ROWS_ = ("eta", "triv")

def data(row, swap):
    d = load(p, row)
    if swap:
        d = dict(d); d["S"], d["D"] = d["D"].copy(), d["S"].copy()
    return d

@parallel(ncpus=NCPU)
def band_job(row, swap, k):
    d = data(row, swap); a, b = BANDS[k]
    A = 1.3 if swap else 1.0
    q = QR(d, band_alpha(b), A=A)
    idx = np.nonzero((TT > a + 1e-9) & (TT <= b + 1e-9))[0]
    sig = SIGD if swap else SIGS
    G = q.lam_grid(sig, TT[idx])
    out = dict(idx=idx.tolist(), G=G, nodes=q.nodes)
    # alpha-independence: the first row of the next band evaluated with this band's alpha
    if k < len(BANDS) - 1:
        out["ov_idx"] = int(idx[-1] + 1); out["ov"] = q.lam_grid(sig, TT[idx[-1] + 1:idx[-1] + 2])[:, 0]
    if not swap:
        il = np.nonzero((TL > a + 1e-12) & (TL <= b + 1e-12))[0]
        L0 = np.zeros(len(il), complex); L1 = np.zeros(len(il), complex)
        for c in range(0, len(il), 1000):
            x, y = q.lam_d(1.0 + 1j * TL[il[c:c + 1000]]); L0[c:c + 1000] = x; L1[c:c + 1000] = y
        out["il"] = il.tolist(); out["L0"] = L0; out["L1"] = L1
    return out

@parallel(ncpus=NCPU)
def mp_job(row, sre, sim):
    # Lambda_D(2 - s) at Im(2 - s) = -sim < 0, swapped row, real A = 1 incomplete-Gamma split
    return lam_mp(data(row, True), complex(2.0 - sre, -sim))

res = {"p": p, "TT": [0.05, 0.05, 800], "SIGS": [-1.0, 0.01, 401], "SIGD": [0.5, 0.01, 251], "TL": [0.001, 0.001, 40000]}
arrs = {}
for row in ROWS_:
    GS = np.full((len(SIGS), len(TT)), np.nan + 0j); GD = np.full((len(SIGD), len(TT)), np.nan + 0j)
    LS0 = np.zeros(len(TL), complex); LS1 = np.zeros(len(TL), complex)
    ovS = []; ovD = []; nodes = {}
    jobs = [(row, sw, k) for sw in (False, True) for k in range(len(BANDS))]
    outs = {}
    for (args, kw), o in band_job(jobs):
        if isinstance(o, str): raise RuntimeError(o)
        outs[(args[1], args[2])] = o
    for (sw, k), o in sorted(outs.items()):
        (GD if sw else GS)[:, o["idx"]] = o["G"]; nodes[(sw, k)] = o["nodes"]
        if not sw: LS0[o["il"]] = o["L0"]; LS1[o["il"]] = o["L1"]
    for (sw, k), o in sorted(outs.items()):
        if "ov" in o:
            G = GD if sw else GS
            (ovD if sw else ovS).append(float(np.max(np.abs(o["ov"] / G[:, o["ov_idx"]] - 1))))
    assert not np.isnan(GS).any() and not np.isnan(GD).any() and np.all(LS0 != 0)
    log("row %s: grids done; QR nodes (S, A=1) %s, (D, A=1.3) %s" % (row, [nodes[(False, k)] for k in range(8)], [nodes[(True, k)] for k in range(8)]))
    log("row %s: alpha-independence on the 7 band-boundary rows: Lambda_S max rel %.1e, Lambda_D max rel %.1e" % (row, max(ovS), max(ovD)))
    # gate (i): Lambda_S(sigma+it) = conj Lambda_D(2 - sigma + it), sigma in [-1, 1.5]
    a_lo = 0; a_hi = int(round((1.5 + 1.0) / 0.01))           # SIGS index range [-1, 1.5]
    mir = np.array([int(round((2.0 - SIGS[a] - 0.5) / 0.01)) for a in range(a_lo, a_hi + 1)])
    LSg = GS[a_lo:a_hi + 1]; LDm = np.conj(GD[mir])
    rel = np.abs(LSg - LDm) / np.abs(LSg)
    rel2 = np.abs(LSg - LDm) / np.maximum(np.abs(LSg), np.abs(LDm))
    # points within 0.02 of a zero of Lambda_S (zeros from ../forward_zeros/zeros_<p>.json)
    Z = json.load(open(os.path.join(FZ, "zeros_%d.json" % p)))[row]["zeros"]
    zz = np.array([complex(z["re"], z["im"]) for z in Z])
    S2 = SIGS[a_lo:a_hi + 1][:, None] + 1j * TT[None, :]
    dmin = np.min(np.abs(S2[..., None] - zz[None, None, :]), axis=2) if len(zz) else np.full(S2.shape, np.inf)
    far = dmin > 0.02
    log("row %s: GATE (i) |Lambda_S(s) - Lambda_D(2-s)|/|Lambda_S(s)| over sigma in [-1,1.5] x t in (0,40] (%d points): "
        "max %.2e, max at distance > 0.02 from every zero of Lambda_S %.2e, 99.9%% quantile %.2e; relative to max(|L_S|,|L_D|): %.2e"
        % (row, rel.size, rel.max(), rel[far].max(), np.quantile(rel, 0.999), rel2.max()))
    # gate (ii): no conjugation, mpmath at Im(2-s) < 0
    tp = [(0.55, 2.0), (0.8, 7.3), (1.1, 15.2), (0.6, 25.5), (1.0, 33.3), (0.7, 39.9), (1.2, 12.0), (0.5, 4.4)]
    mperr = []
    for (args, kw), v in mp_job([(row, a, b) for (a, b) in tp]):
        s = complex(args[1], args[2]); k = min(int(math.floor((float(s.imag) - 1e-9) / 5.0)), 7)
        w = QR(data(row, False), band_alpha(BANDS[k][1])).lam([s])[0]
        mperr.append((args[1], args[2], float(abs(w / v - 1))))
    log("row %s: GATE (ii) Lambda_S(s) [QR, A=1] vs Lambda_D(2-s) [mpmath split, Im(2-s)<0, no conjugation]: %s"
        % (row, ["%.2f+%.1fi:%.1e" % e for e in sorted(mperr)]))
    gate_ok = bool(rel[far].max() < 1e-10 and max(e[2] for e in mperr) < 1e-10)
    log("row %s: gate 1e-10 (away from zeros, and mpmath points): %s" % (row, "PASS" if gate_ok else "FAIL"))
    res[row] = dict(alpha_ov_S=ovS, alpha_ov_D=ovD, gate_rel_max=float(rel.max()), gate_rel_far=float(rel[far].max()),
                    gate_rel_q999=float(np.quantile(rel, 0.999)), gate_rel_vs_max=float(rel2.max()), gate_mp=mperr, gate_pass=gate_ok,
                    nodes_S=[nodes[(False, k)] for k in range(8)], nodes_D=[nodes[(True, k)] for k in range(8)])
    arrs["LS_" + row] = GS; arrs["LD_" + row] = GD; arrs["line0_" + row] = LS0; arrs["line1_" + row] = LS1
np.savez_compressed("hbgrid_%d.npz" % p, TT=TT, SIGS=SIGS, SIGD=SIGD, TL=TL, **arrs)
json.dump(res, open("hbgrid_%d.json" % p, "w"), indent=1, default=float)
log("done")
