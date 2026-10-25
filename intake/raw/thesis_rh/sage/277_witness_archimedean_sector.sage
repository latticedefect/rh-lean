"""
277_witness_archimedean_sector.sage (2026-09-02, W1 drive)

Design A: the level-p Fricke-split scattering-channel local phase correction
delta_p^pm(r) to the level-1 phase density d_1(r) (proof.md "THE DRIVE,
CONTINUED" 2026-08-31 item 1; sage/226_eisenstein_phase_measure.sage for
d_1). Closed form (hand-derived, notes/W1_archimedean_witness_2026-09-02.md
Sec.2):
  N_pm(1/2+ir) = (p-1) +- 2i sqrt(p) sin(r log p),  Den(1/2+ir) = p e^{2ir log p} - 1
  D(r) = p^2 - 2p cos(2r log p) + 1  (= |N_pm|^2 = |Den|^2, unitarity)
  delta_p^pm(r) = (log p)/(2 pi D(r)) * [ +-2 sqrt(p)(p-1) cos(r log p) - 2p(p - cos(2r log p)) ]
Predicted (registered before running): delta_p^pm(r) -> -(log p)/pi uniformly in
r as p -> inf, residual O(log p / sqrt p); sum channel -> -2 log(p)/pi with a
FASTER O(log p / p) residual; diff channel -> 0. Window pairing
Q_p^local(g) = int ghat(2r,L)^2 delta_p^pm(r) dr is predicted to diverge like
-(log p/pi) * kappa_g, kappa_g = int ghat(2r,L)^2 dr -- NOT converge to any
piece of P(g,L) = 2 M0(g)^2 + arch(g).

Design B: the small-x floor obstruction -- P(g,L) computed exactly (231's
window analytics, reused verbatim) at L in {0.5,0.8,1.0,1.2,1.3} (x=e^L<4),
where the crystal witness (support m <= e^{L/2}) is identically empty.

Design C: e(L) (231's photon/Eisenstein-direction functional, reused
verbatim) vs M0(L) growth across L=4,6 -- tests "photon = discretized pole".

Gates: (i) finite-difference check of the closed-form delta_p^pm against
direct numerical differentiation of arg(N_pm)-arg(Den) at sample (p,r);
(ii) unitarity |N_pm|^2 == D(r) algebraic identity at sample points.

Cost count: 7 p-values x 2 signs x ~40000-point r-grid (numpy, vectorized,
<5s total) + 7 mpmath.quad archimedean integrals (~2-4s each, ~20s total) +
finite-difference gate (70 points, instant) + sage factor()/sigma() calls for
7 L-values (instant). No BrandtModule / Hecke matrices needed (Design A/B/C
are analytic; the finding IS that no finite discrete Hecke data reaches this
sector -- see notes file). Single process, no @parallel. ETA ~2 minutes.
Receipts written incrementally to sage/_out/277_*.json (every Sage number
through int()/float()/str() before json).
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi, atan2
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

TOWER_P = [101, 167, 173, 211, 499, 1009, 2003]

# ---------- reused verbatim from 231_born_krein_witness.sage ----------

def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L - t) / 2.0) + ((L - t) / 2.0) * cosh(t / 2.0)

def ghat(tau, L):
    a = 0.5
    from math import sin as msin, cos as mcos
    num = a * sinh(a * L / 2.0) * mcos(tau * L / 2.0) + tau * cosh(a * L / 2.0) * msin(tau * L / 2.0)
    return 2.0 * num / (a * a + tau * tau)

def ghat_arr(tau, L):
    a = 0.5
    num = a * sinh(a * L / 2.0) * np.cos(tau * L / 2.0) + tau * cosh(a * L / 2.0) * np.sin(tau * L / 2.0)
    return 2.0 * num / (a * a + tau * tau)

def sup(L):
    X = exp(L / 2.0)
    out = []
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            out.append((int(n), float(mlog(int(f[0][0])))))
        n += 1
    return out

# ---------- window analytics: M0, P (=2M0^2+arch), comb, W, c, e ----------
# reused verbatim (231's win{} loop), extended to the small-L Design-B levels.

L_LIST = [0.5, 0.8, 1.0, 1.2, 1.3, 4.0, 6.0]
win = {}
for L in L_LIST:
    X = exp(L)
    M0 = L / 2.0 + sinh(L / 2.0)

    def integrand(tau, L=L):
        tt = float(tau)
        k = float(digamma(mpc(0.25, tt / 2.0)).real) - mlog(mpi)
        return ghat(tt, L) ** 2 * k

    arch = float(mpquad(integrand, [0, 2, 5, 20, 100, 1000, 10000, 100000])) / mpi
    P = 2.0 * M0 * M0 + arch
    comb = 0.0
    n_primepow_leq_x = 0
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            comb += float(mlog(int(f[0][0]))) * Acorr(mlog(n), L) / msqrt(n)
            n_primepow_leq_x += 1
        n += 1
    W = P - 2.0 * comb
    s = sup(L)
    c = {m: lam * (1.0 + 1.0 / m) / 2.0 for m, lam in s}
    e = sum(cm / msqrt(m) * float(sigma(m, 1)) for m, cm in c.items())
    win[L] = dict(L=float(L), x=float(X), M0=float(M0), arch=float(arch), P=float(P),
                  comb=float(comb), W=float(W), e=float(e),
                  n_primepow_leq_x=int(n_primepow_leq_x), n_primepow_leq_sqrtx=int(len(c)),
                  crystal_support_empty=bool(len(c) == 0))
    print("L=%.1f x=%.3f M0=%.4f P=%.6f comb=%.6f W=%.6f e=%.4f n_leq_x=%d n_leq_sqrtx=%d" %
          (L, X, M0, P, comb, W, e, n_primepow_leq_x, len(c)), flush=True)
    with open(os.path.join(OUTDIR, "277_window_analytics.jsonl"), "a") as f:
        f.write(json.dumps(win[L]) + "\n")

# ---------- Design A: delta_p^pm closed form + finite-difference gate ----------

def delta_pm(p, r, sign):
    lp = mlog(p)
    D = p * p - 2.0 * p * np.cos(2.0 * r * lp) + 1.0
    bracket = sign * 2.0 * msqrt(p) * (p - 1.0) * np.cos(r * lp) - 2.0 * p * (p - np.cos(2.0 * r * lp))
    return lp / (2.0 * mpi * D) * bracket

def Delta_phase(p, r, sign):
    lp = mlog(p)
    return atan2(sign * 2.0 * msqrt(p) * float(np.sin(r * lp)), p - 1.0)

def Beta_phase(p, r):
    lp = mlog(p)
    return atan2(p * float(np.sin(2.0 * r * lp)), p * float(np.cos(2.0 * r * lp)) - 1.0)

gate_rows = []
h = 1.0e-4
for p in TOWER_P:
    for r in [0.5, 1.3, 2.7, 5.1, 9.4]:
        for sign in [1, -1]:
            phi_p = Delta_phase(p, r + h, sign) - Beta_phase(p, r + h)
            phi_m = Delta_phase(p, r - h, sign) - Beta_phase(p, r - h)
            wrap_flag = bool(abs(phi_p - phi_m) > mpi)
            fd = (phi_p - phi_m) / (2.0 * h)
            closed = float(delta_pm(p, r, sign)) * 2.0 * mpi  # un-normalize: fd is d/dr(phase), delta_pm carries the 1/2pi
            diff = abs(fd - closed)
            row = dict(p=int(p), r=float(r), sign=int(sign), fd=float(fd), closed=float(closed),
                       diff=float(diff), wrap_flag=wrap_flag)
            gate_rows.append(row)
            with open(os.path.join(OUTDIR, "277_gate_fd.jsonl"), "a") as f:
                f.write(json.dumps(row) + "\n")
print("gate: %d rows, max diff (excl wrap-flagged) = %.3e" %
      (len(gate_rows), max([r["diff"] for r in gate_rows if not r["wrap_flag"]])), flush=True)

# unitarity algebraic identity gate: |N_pm|^2 == D(r) at sample points
uni_rows = []
for p in TOWER_P:
    for r in [0.7, 4.4, 11.0]:
        lp = mlog(p)
        Dr = p * p - 2.0 * p * float(np.cos(2.0 * r * lp)) + 1.0
        Npm2 = (p - 1.0) ** 2 + 4.0 * p * float(np.sin(r * lp)) ** 2
        uni_rows.append(dict(p=int(p), r=float(r), D=float(Dr), Npm2=float(Npm2),
                              resid=float(abs(Dr - Npm2))))
json.dump(uni_rows, open(os.path.join(OUTDIR, "277_gate_unitarity.json"), "w"), indent=1)
print("unitarity gate max resid = %.3e" % max(u["resid"] for u in uni_rows), flush=True)

# ---------- Design A: full grid, asymptotic residual, window pairing ----------

DR = 0.02
RMAX = 800.0
r_grid = np.arange(0.02, RMAX, DR)
mask_small = (r_grid >= 0.5) & (r_grid <= 60.0)

kappa_g = {}
for L in [4.0, 6.0]:
    gh2 = ghat_arr(2.0 * r_grid, L) ** 2
    kappa_g[str(float(L))] = dict(R200=float(np.trapz(gh2[r_grid <= 200.0], r_grid[r_grid <= 200.0])),
                       R400=float(np.trapz(gh2[r_grid <= 400.0], r_grid[r_grid <= 400.0])),
                       R800=float(np.trapz(gh2, r_grid)))
print("kappa_g:", kappa_g, flush=True)
json.dump(kappa_g, open(os.path.join(OUTDIR, "277_kappa_g.json"), "w"), indent=1)

designA = []
for p in TOWER_P:
    lp = mlog(p)
    d_plus = delta_pm(p, r_grid, 1)
    d_minus = delta_pm(p, r_grid, -1)
    d_sum = d_plus + d_minus
    d_diff = d_plus - d_minus

    resid_plus = d_plus + lp / mpi
    resid_minus = d_minus + lp / mpi
    resid_sum = d_sum + 2.0 * lp / mpi

    small = mask_small
    max_resid_plus = float(np.max(np.abs(resid_plus[small])))
    max_resid_minus = float(np.max(np.abs(resid_minus[small])))
    max_resid_sum = float(np.max(np.abs(resid_sum[small])))
    max_abs_diff = float(np.max(np.abs(d_diff[small])))
    pred_bound = 3.0 * lp / (mpi * msqrt(p))
    frac_neg_plus = float(np.mean(d_plus[small] < 0.0))
    frac_neg_minus = float(np.mean(d_minus[small] < 0.0))

    row = dict(p=int(p), log_p=float(lp),
               max_resid_delta_plus=max_resid_plus, max_resid_delta_minus=max_resid_minus,
               max_resid_delta_sum=max_resid_sum, max_abs_delta_diff=max_abs_diff,
               pred_bound_3logp_over_sqrtp=float(pred_bound),
               ratio_plus_to_pred=float(max_resid_plus / pred_bound),
               ratio_minus_to_pred=float(max_resid_minus / pred_bound),
               frac_negative_plus=frac_neg_plus, frac_negative_minus=frac_neg_minus)

    for L in [4.0, 6.0]:
        gh2 = ghat_arr(2.0 * r_grid, L) ** 2
        for sign_name, dvals in [("plus", d_plus), ("minus", d_minus)]:
            m200 = r_grid <= 200.0
            m400 = r_grid <= 400.0
            Q200 = float(np.trapz((gh2 * dvals)[m200], r_grid[m200]))
            Q400 = float(np.trapz((gh2 * dvals)[m400], r_grid[m400]))
            Q800 = float(np.trapz(gh2 * dvals, r_grid))
            pred_Q = -(lp / mpi) * kappa_g[str(float(L))]["R800"]
            row["Q_local_%s_L%d_R200" % (sign_name, int(L))] = Q200
            row["Q_local_%s_L%d_R400" % (sign_name, int(L))] = Q400
            row["Q_local_%s_L%d_R800" % (sign_name, int(L))] = Q800
            row["Q_local_%s_L%d_pred" % (sign_name, int(L))] = float(pred_Q)
            row["Q_local_%s_L%d_over_logp" % (sign_name, int(L))] = float(Q800 / lp)
            row["Q_local_%s_L%d_pred_over_logp" % (sign_name, int(L))] = float(-kappa_g[str(float(L))]["R800"] / mpi)

    designA.append(row)
    with open(os.path.join(OUTDIR, "277_designA.jsonl"), "a") as f:
        f.write(json.dumps(row) + "\n")
    print("p=%5d max_resid+=%.4f max_resid-=%.4f max_resid_sum=%.4f max|diff|=%.4f pred_bound=%.4f "
          "ratio+=%.2f ratio-=%.2f fracneg+=%.2f Q+_L4/logp=%.3f pred=%.3f" %
          (p, max_resid_plus, max_resid_minus, max_resid_sum, max_abs_diff, pred_bound,
           row["ratio_plus_to_pred"], row["ratio_minus_to_pred"], frac_neg_plus,
           row["Q_local_plus_L4_over_logp"], row["Q_local_plus_L4_pred_over_logp"]), flush=True)

# ---------- Design C: e(L) vs M0(L) growth ----------
designC = dict(
    M0_4=win[4.0]["M0"], M0_6=win[6.0]["M0"], e_4=win[4.0]["e"], e_6=win[6.0]["e"],
    ratio_M0_6_over_4=float(win[6.0]["M0"] / win[4.0]["M0"]),
    ratio_e_6_over_4=float(win[6.0]["e"] / win[4.0]["e"]) if win[4.0]["e"] != 0 else None,
)
if designC["ratio_e_6_over_4"] is not None:
    designC["ratio_of_ratios_e_over_M0"] = float(designC["ratio_e_6_over_4"] / designC["ratio_M0_6_over_4"])
print("Design C:", designC, flush=True)
json.dump(designC, open(os.path.join(OUTDIR, "277_designC.json"), "w"), indent=1)

# ---------- final aggregate ----------
out = dict(window_analytics={str(L): win[L] for L in L_LIST},
           gate_fd_max_diff=float(max([r["diff"] for r in gate_rows if not r["wrap_flag"]])),
           gate_fd_n_wrap_flagged=int(sum(1 for r in gate_rows if r["wrap_flag"])),
           gate_unitarity_max_resid=float(max(u["resid"] for u in uni_rows)),
           kappa_g=kappa_g, designA=designA, designC=designC)
json.dump(out, open(os.path.join(OUTDIR, "277_witness_archimedean_sector.json"), "w"), indent=1)
print("277 DONE", flush=True)
