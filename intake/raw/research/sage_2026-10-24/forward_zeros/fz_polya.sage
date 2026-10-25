# Task 3: Polya's criterion on the level's line Re s = 1.  Usage: OPENBLAS_NUM_THREADS=1 sage fz_polya.sage NCPU
#   -> polya.json, polya.log
# Lambda_p(1 + it) = int phi(u) e^{itu} du, phi(u) = theta_S(e^u) e^u (real). Fricke (KAPPA = +1) gives
# phi(-u) = theta_D(e^u) e^u =: phi_D(u). Even part phi_e = (phi + phi_D)/2 has Fourier transform
# A(1+it) = Re Lambda(1+it) (= (Lambda_S(s) + Lambda_D(s))/2 on the line); odd part phi_o -> i Im Lambda(1+it).
# triv: D = S, so phi is even and Lambda(1+it) is real. eta: phi is not even.
# Measured per (p, row): evenness ||phi_o||_1/||phi_e||_1; positivity of phi, phi_e; log-concavity of phi and
# phi_e in u (second differences of log, step 1e-4 on [-U, U], U = log T_END); Turan inequalities for the
# moments b_k = int u^{2k} phi_e (necessary for A in Laguerre-Polya class): b_k^2 >= (2k-1)/(2k+1) b_{k-1} b_{k+1},
# k = 1..40; Laguerre inequality on the line, f(t) = A(1+it): f'^2 - f f'' = (Im L')^2 + Re L Re L'' >= 0,
# t in (0, 40] step 0.002 (QR with analytic derivatives); real zeros of A and of B = Im Lambda on the line and
# their interlacing (Hermite-Biehler); zeros of A(s) in [0.01, 1.99] x (0, 40] by the grid argument principle
# (sigma_a = 1 + 0.02(a - 49.5), t as fz_zeros); for eta the ratio |Lambda_D(s)|/|Lambda_S(s)| =
# |Lambda_S(2 - s)|/|Lambda_S(s)| on that grid on each side of the line.
import sys, os, json, math, time
sys.path.insert(0, os.getcwd())
import numpy as np
from fz_common import *
sys.stdout.reconfigure(line_buffering=True)
NCPU = int(sys.argv[1]) if len(sys.argv) > 1 else 12
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a)
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.32)]
SIGS = 1.0 + 0.02 * (np.arange(100) - 49.5)
TT = 0.011 + 0.02 * np.arange(2001)          # to 40.011
TL = 0.002 * np.arange(1, 20001)             # line, (0, 40]

@parallel(ncpus=NCPU)
def band_job(p, row, k):
    d = load(p, row); a, b = BANDS[k]
    q = QR(d, band_alpha(b))
    idx = np.nonzero((TT >= a) & (TT < b))[0]
    G = q.lam_grid(SIGS, TT[idx])
    il = np.nonzero((TL > a) & (TL <= b))[0] if k else np.nonzero(TL <= b)[0]
    L0, L1, L2 = q.lam_d2(1.0 + 1j * TL[il])
    return idx.tolist(), G, il.tolist(), L0, L1, L2

def logsumexp(x):
    m = np.max(x); return m + math.log(np.sum(np.exp(x - m)))

def sign_changes(x, f):
    k = np.nonzero(np.sign(f[1:]) != np.sign(f[:-1]))[0]
    return [float(x[i] - f[i] * (x[i + 1] - x[i]) / (f[i + 1] - f[i])) for i in k]

res = {}
for p in LEVELS:
    jobs = [(p, row, k) for row in ("triv", "eta") for k in range(len(BANDS))]
    out = {}
    for (args, kw), val in band_job(jobs): out[(args[1], args[2])] = val
    for row in ("triv", "eta"):
        d = load(p, row)
        n1 = int(np.nonzero(d["S"])[0][0])
        tend = (690 + math.log(abs(d["S"][n1]))) * math.sqrt(p) / (2 * math.pi * n1)
        U = math.log(tend)
        u = np.linspace(-U, U, 200001); h = u[1] - u[0]
        sg, la, l1, l2 = theta_S_real(d, np.exp(u))
        assert np.all(sg > 0)
        lphi = la + u; lphiD = lphi[::-1]
        lphe = np.logaddexp(lphi, lphiD) - math.log(2)
        m = lphe.max()
        phi = np.exp(lphi - m); phiD = np.exp(lphiD - m); phe = np.exp(lphe - m)
        odd_ratio = float(np.sum(np.abs(phi - phiD)) / np.sum(phi + phiD))
        sec = lambda f: (f[2:] - 2 * f[1:-1] + f[:-2]) / h ** 2
        keep = lphe[1:-1] > m - 600
        lc_phi = float(np.max(sec(lphi)[keep])); lc_phe = float(np.max(sec(lphe)[keep]))
        lc_phe_where = [float(x) for x in u[1:-1][keep][sec(lphe)[keep] > 0][[0, -1]]] if np.any(sec(lphe)[keep] > 0) else []
        umode = float(u[np.argmax(lphi)]); umode_e = [float(x) for x in u[np.nonzero((lphe[1:-1] > lphe[:-2]) & (lphe[1:-1] > lphe[2:]))[0] + 1]]
        # Turan
        lab = np.abs(u); lab[lab == 0] = 1e-300
        KT = 300
        lb = [logsumexp(2 * k * np.log(lab) + lphe) + math.log(h) for k in range(KT + 2)]
        tur = [2 * lb[k] - (math.log((2 * k - 1) / (2 * k + 1)) + lb[k - 1] + lb[k + 1]) for k in range(1, KT + 1)]
        # line data
        L0 = np.zeros(len(TL), complex); L1 = np.zeros(len(TL), complex); L2 = np.zeros(len(TL), complex)
        G = np.zeros((len(SIGS), len(TT)), complex)
        for k in range(len(BANDS)):
            idx, Gk, il, a0, a1, a2 = out[(row, k)]
            G[:, idx] = Gk; L0[il] = a0; L1[il] = a1; L2[il] = a2
        A = L0.real; B = L0.imag
        lag = L1.imag ** 2 + L0.real * L2.real
        lag_rel = lag / (np.abs(L1.imag) ** 2 + np.abs(L0.real * L2.real))
        zA = sign_changes(TL, A); zB = sign_changes(TL, B) if row == "eta" else []
        # interlacing of A and B zeros
        inter = None
        if row == "eta" and zA and zB:
            allz = sorted([(z, "A") for z in zA] + [(z, "B") for z in zB])
            inter = all(allz[i][1] != allz[i + 1][1] for i in range(len(allz) - 1))
        # zeros of A(s) on the symmetric grid
        GA = 0.5 * (G + np.conj(G[::-1, :]))      # Lambda_S(2 - s) = conj(Lambda_S(2 - conj s)) = conj(G[99-a, b])
        def cellwind(V):
            dS = np.angle(V[1:, :] / V[:-1, :]); dT = np.angle(V[:, 1:] / V[:, :-1])
            W = (dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi)
            return np.rint(W), float(np.max(np.abs(W - np.rint(W))))
        WA, nA = cellwind(GA)
        cells = np.argwhere(WA != 0)
        on_line_cells = int(sum(WA[a, b] for (a, b) in cells if a == 49))
        B_tot = B_on = None
        if row == "eta":      # for triv B vanishes identically (self-dual)
            GB = 0.5 * (G - np.conj(G[::-1, :]))
            WB, nB = cellwind(GB)
            B_tot = int(WB.sum()); B_on = int(sum(WB[a, b] for (a, b) in np.argwhere(WB != 0) if a == 49))
        off_line_cells = int(sum(WA[a, b] for (a, b) in cells if a != 49))
        r = dict(odd_over_even_L1=odd_ratio, phi_positive=True, max_logconc_phi=lc_phi, max_logconc_phi_e=lc_phe,
                 logconc_phi_e_violation_u_range=lc_phe_where, u_mode_phi=umode, u_modes_phi_e=umode_e,
                 turan_log_margin_min=float(min(tur)), turan_k_at_min=int(1 + int(np.argmin(tur))), turan_fail_k=[k + 1 for k in range(KT) if tur[k] < 0], turan_margin_k=[[k, float(tur[k - 1])] for k in (1, 2, 5, 10, 20, 40, 80, 150, 300)],
                 laguerre_min_rel=float(np.min(lag_rel)), laguerre_t_at_min=float(TL[np.argmin(lag_rel)]),
                 laguerre_fail_t=[float(x) for x in TL[lag < 0][:20]], laguerre_n_fail=int(np.sum(lag < 0)),
                 A_real_zeros=len(zA), A_real_zeros_list=zA, B_real_zeros=len(zB), B_real_zeros_list=zB, AB_interlace=inter,
                 A_zeros_grid_total=int(WA.sum()), A_zeros_grid_on_line_cells=on_line_cells, A_zeros_grid_off_line=off_line_cells,
                 A_grid_nonint=nA, B_zeros_grid_total=B_tot, B_zeros_grid_on_line_cells=B_on)
        if row == "eta":
            R = np.abs(G[::-1, :]) / np.abs(G)       # |Lambda_D(s)| / |Lambda_S(s)| at (SIGS[a], TT[b])
            right = SIGS > 1
            r["ratio_D_over_S_max_right"] = float(R[right].max()); r["ratio_D_over_S_min_left"] = float(R[~right].min())
            r["ratio_D_over_S_at_sigma"] = {"%.2f" % SIGS[a]: [float(R[a].min()), float(R[a].max())] for a in (50, 55, 60, 75, 99, 49, 44, 24, 0)}
        res["%d_%s" % (p, row)] = r
        log("p=%d row=%s: ||phi_o||_1/||phi_e||_1 = %.3e; phi > 0 on [-%.2f, %.2f]; mode of phi at u = %.4f; modes of phi_e at u = %s"
            % (p, row, odd_ratio, U, U, umode, ["%.4f" % x for x in umode_e[:4]]))
        log("   log-concavity in u: max (log phi)'' = %.4g; max (log phi_e)'' = %.4g %s" % (
            lc_phi, lc_phe, ("(violated on u in [%.3f, %.3f])" % tuple(lc_phe_where)) if lc_phe_where else "(concave)"))
        log("   Turan b_k^2 >= (2k-1)/(2k+1) b_{k-1}b_{k+1}, k=1..%d: min log-margin %.4g at k=%d; failures at k = %s; margins (k:m) %s" % (
            KT, min(tur), r["turan_k_at_min"], r["turan_fail_k"][:10], " ".join("%d:%.3g" % tuple(x) for x in r["turan_margin_k"])))
        log("   Laguerre f'^2 - f f'' >= 0 for f(t) = Re Lambda(1+it), t in (0,40] step 0.002: min relative %.4g at t = %.3f; %d failures %s" % (
            r["laguerre_min_rel"], r["laguerre_t_at_min"], r["laguerre_n_fail"], ["%.3f" % x for x in r["laguerre_fail_t"][:8]]))
        log("   real zeros on (0,40]: A = Re Lambda(1+it): %d; B = Im Lambda(1+it): %d; interlacing: %s" % (len(zA), len(zB), inter))
        log("   zeros of A(s) = (Lambda_S(s)+Lambda_D(s))/2 in [0.01,1.99]x(0.011,40.011] (grid): total %d, in the two cells straddling Re s=1: %d, elsewhere: %d (max |W-round W| %.1e)" % (
            int(WA.sum()), on_line_cells, off_line_cells, nA))
        if row == "eta":
            log("   zeros of B(s) = (Lambda_S(s)-Lambda_D(s))/2i in the same box (grid): total %d, in the two cells straddling Re s=1: %d" % (B_tot, B_on))
        if row == "eta":
            log("   |Lambda_D/Lambda_S|: max over Re s > 1 (grid) %.4g, min over Re s < 1 %.4g; at sigma: %s" % (
                r["ratio_D_over_S_max_right"], r["ratio_D_over_S_min_left"],
                " ".join("%s:[%.3g,%.3g]" % (k, v[0], v[1]) for k, v in r["ratio_D_over_S_at_sigma"].items())))
json.dump(res, open("polya.json", "w"), indent=1, default=float)
log("done")
