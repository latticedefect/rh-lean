# compute/sage/link5.py -- driver for the link-5 experiment (run 2026-10-27; Tom: "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff", then "so can't you refine and test and make this fit";
# LIVE_PROOF 0.4 items 7, 10, 11, new item 12; hints register H84 - H86, new H87).
# NOT a .sage script: plain Python 3 that uses Sage for the Brandt module (BrandtModule, charpoly, theta series of the CM cells) and numpy / mpmath for the rest, so it is run with `sage -python`
# (Sage 10.9: Python 3.14.3, numpy 2.4.4, mpmath 1.4.1), from the repository root:
#     [L5_OUT=<folder>] sage -python compute/sage/link5.py
# This file is the CHEAP EXACT PART of the experiment and nothing else (p = 5003 only; 4 - 8 min depending on machine load, nearly all of it the contour shift of (C)):
#   (A) the dictionary and the pencil at 5003 (H = 418): the pencil form pen_l(x, y) = <x, (4 l - T_l^2) y> in the Eichler product <x, y> = x^* diag(u)^-1 y has inertia (H - 1, 0, 1) at l = 2, 3 (numerics and an exact Sturm count on the characteristic polynomial);
#       the single negative direction is the photon (eigenvalue l + 1 > 2 sqrt l), every other |eigenvalue| < 2 sqrt l (so no cusp form has |a_l| = 2 sqrt l: z = 0);
#   (A') Sylvester / Weyl, the content of the Lean hypothesis of `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram` (hGram : forall a b, matForm Q a b = gramForm (B.pen l) vec a b, Q any Hermitian matrix, vec any Brandt vectors): on this pen_2, a symmetric Q (6 x 6) with at most one negative eigenvalue is
#       a Gram matrix of explicit vectors (built here, residual ~1e-13), one with all eigenvalues >= 0 is the Gram of photon-free vectors, and for every Gram matrix of every vec the distance to a Q is >= -lambda_2(Q) (any vec) and >= -lambda_1(Q) (photon-free vec) (Weyl; the bound is attained by the constructed nearest Gram;
#       2000 random vec never go below it): so the hypothesis holds for Q iff n_-(Q) <= 1 (photon-free: Q >= 0). A recipe can only help PROVE it, not decide it;
#   (A'') the rows dictionary: the pencil Gram of the Hecke orbit T(m) P, m <= 12, P = P_eta, P_0 (the CM(-108) vectors), computed DIRECTLY in the Brandt module (theta columns of the three CM cells against all 418 classes) equals the integer combination of the cached rows
#       pen_l(T(m)P, T(n)P) = sum_{d | (m, n)} d [3 l G(k) - sum_{e | (l^2, k)} e G(l^2 k / e^2)], k = mn/d^2, G = S (eta row) or the P_0 row  (ip: sum_d d G(mn/d^2)), to rounding: every pencil Gram of the experiment is an exact function of the rows;
#   (B) the row extension (l5_extend_rows.sage's gate, restated): the theta-series extension of M(n) for the three CM cells to n = 20000 reproduces the cache's M(n) on n <= NMAX = 7560 and the cached rows S (eta), the P_0 row, D (eta), D (P_0) exactly; the extended eta row has Deligne ratio <= 0.2 on 2 <= n <= 20000;
#   (C) the Weil side at the smallest span (a = (log 46)/8, support |w| < a; cosine M = 16 and thesis M = 6): Q_eta = arch_108 - 2 comb_eta^{1s} and Q_level = arch_p + log(p/108) A0 + Gamma_corr - comb_eta^{1s} - log N0 A0 - comb_D^rem (the receipt dual_remainder's object at centre 1/2), comb_D^rem by a contour shift
#       (I_X minus the located zeros of P_D with Re w > X, the receipt dual_remainder's far zeros) at X = 5 and X = 6; per-eigenvalue inertia (an eigenvalue counts as resolved when |lambda| exceeds 10 x its shift between X = 5 and X = 6); the conductor coefficient log(p/108N0); the Lean hypothesis (kappa <= 1) and its minimal defect (-lambda_2, -lambda_1).
#   A rule for these items only (never set by hand) ends the file. The pass lines of items (5) and (6) are the run's own numbers (a reproduction, not a prediction); the proposal's stated expectation for a = L/4, L/8 was kappa(Q_level) >= 1 (proposal.md section 5), which thesis a = L/8 (kappa = 0) does not meet. Everything else (the other two supports a = L/2, L/4; the second evaluation by the binned arb log; the pencil Grams under the maps M1, M2 and the refinements (i), (ii); the limit-compatible form (iv); the fixed-support runs at 20021 and 50021; the far-zero weights) is the
#   agent's scripts in compute/sage/link5/ (README.md there: run order, inputs), which this driver IMPORTS UNCHANGED (l5core.py). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by this file;
#   the receipt's VERDICT (negative: link 5 fails on 4 of 6 spans at 5003 and 5 of 8 span-levels at 20021 / 50021) is not decided by this file.
# STATUS: the experiment was run by an agent in a scratch folder, script by script (2026-10-27, proposal 10:11, scratch files 10:12 to 11:00 EDT, about 50 minutes at machine load 3 - 5). This driver was assembled when the run was PACKAGED and re-executed then (see the receipt's RUN.md).
#
# ---- PROPOSAL (written before any computation, 2026-10-27 about 10:10 EDT; the full text is receipts/2026-10-27_link5/proposal.md, the agent's, copied as it was) ----
QUESTION   = ("Tom, 2026-10-27: 'are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff', then 'so can't you refine and test and make this fit'. The missing arrow (link 5) is the passage from the pencil Gram (rows used linearly, "
              "Brandt vectors v_g; Pontryagin index 1, the photon; sealed conditional RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram) to the level's Weil form Q_level (log-derivative, dual at frequencies log(n/N0), inside every window): on the same window spans, with the dual in, in the Lean's normalisation, "
              "is Q_level a pencil Gram of some Brandt vectors (some vec with matForm Q = gramForm (pen l) vec), with what defect, and can a refined pencil side (Fricke-twisted, conductor-normalised) or the limit-compatible Weil side be made to fit; at fixed support as p grows?")
HYPOTHESIS = ("Derived before computing (proposal.md section 1, F1 and F2): (F1) Sylvester: pen_l has inertia (H - 1 - z, z, 1), so for m <= H - 1 - z, Q is a pen-Gram of some vec iff n_-(Q) <= 1 (photon-free: Q >= 0), and every vec misses Q by at least -lambda_2(Q) (-lambda_1): the hypothesis of the sealed conditional is exactly kappa(Q_level | V) <= 1. "
              "(F2) Weil's criterion in Pontryagin form for Lambda_S itself: an off-line zero pair adds 2(aa^T - bb^T), so kappa(Q_level | V) <= #off-line pairs, with equality attained by rich enough spans of any support. Prediction: link 5 as stated is false at 5003 on rich enough spans; the conductor cancellation ('weights cancel in total') "
              "is a statement about A0's coefficient and holds (|log(p/108N0)| = 0.0145, 0.0033, 0.0018); the defect sits in the off-line zeros carried by comb_D^rem; the refinements stay bounded below by -lambda_2; stated expected outcome: kappa(Q_eta) = 0 everywhere, kappa(Q_level) = 3 (cosine) / 2 (thesis) at a = L/2, smaller but >= 1 at a = L/4, L/8; "
              "(iv) the limit-compatible form indefinite at 5003.")
REFUTES    = ("Agent (proposal.md section 5): the hypothesis is FALSE on a span if kappa(Q_level | V) >= 2 resolved beyond the two-way error bar; TRUE (existentially) if kappa <= 1, and then the recipes are reported as recipes; 'fits' only if a registered refinement meets its line (|| Q_level - Gram_i || < 1e-3 || Q_level ||, impossible if kappa(Q_level) >= 2). "
              "This driver (cheap part): any item of its rule failing.")
NODES      = ["RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram", "RH_PencilGaps_pencilGram_card_negEigen_le_one", "RH_PencilGaps_gramForm_pen_eq_matForm", "RH_BrandtTower_pen_gram_noNegPlane", "RH_BrandtProbe_exists_stripLevel_principal", "RH_CMStrip_completed_swap"]   # proposal.md lists none; the first four are the sealed statements whose hypothesis is analysed (the conditional, its card lemma, the Gram dictionary, the Gram bound), the last two those of the run's rows (the strip level with the D row) and of the swap through which the far zeros are the zeros of P_D; RH.LocalWeil.* and RH.KreinLanger.* were read too (not listed); no Lean was written or run
# ---- PARAMETERS AND PRECISION (this part) ----
# p = 5003, N = 46, N0 = 47, H = 418, L = log 46, a = L/8, window grid 2^13 points for the spans (l5core.Span), Gauss-Legendre 600 nodes for the kernel integrals, contour shift on a segment of height 3500 at step 0.01 (X = 5) and 0.02 (X = 6), float64.
# Pencil: float64 eigenvalues of the symmetrised Hecke operator, exact Sturm count on charpoly(T_l). Rows: float64 integers, exact for the rows. The agent checked floats against mpmath at one point (l5_mpcheck.py: 1e-12; receipt log).
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, math, datetime, platform, subprocess
sys.dont_write_bytecode = True
sys.stdout.reconfigure(line_buffering=True)
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "link5")                      # the agent's scripts, unchanged (l5core.py is imported)
sys.path.insert(0, SCR)
import numpy as np
NAME = "link5"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("L5_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "link5_rule.json")):
    raise SystemExit("link5_rule.json already exists in %s: a rerun is a new dated folder (set L5_OUT); stop, do not overwrite" % OUT)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "link5_driver.log"), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a, flush=True)
from sage.all import BrandtModule, ZZ, QQ, diagonal_matrix, version
from math import gcd
import l5core
from l5core import Span, dualfree_pieces, combD_cs, gen_eig, inertia, sub, SPANS, BR, RC, INTAKE
p = 5003; N = p // 108; N0 = N + 1; L5 = math.log(N); AA = L5 / 8
okr = {}
info = {}
rng = np.random.default_rng(20261027)

# ============================ (A) the pencil at 5003 ============================
log("(A) Brandt module at p = %d" % p)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
T = {q: Br.hecke_matrix(q) for q in (2, 3)}
mw = Br.monodromy_weights(); u = [2 * ZZ(x) for x in mw]
mass_ok = bool(sum(QQ(1) / x for x in u) == QQ(p - 1) / 24)
uf = np.array([float(x) for x in u]); usq = np.sqrt(uf)
log("H = %d; unit counts %s; Eichler mass sum 1/u = (p-1)/24: %s" % (H, sorted(set(int(x) for x in u)), mass_ok))
pen = {}; pencil_ok = True; pen_info = {}
for q in (2, 3):
    Tq = T[q]
    Mq = Tq * diagonal_matrix(QQ, u)                                  # M_q = T_q diag(u) symmetric (self-adjointness for <x, y> = x^* diag(u)^-1 y)
    sym = bool(Mq == Mq.transpose()); rows1 = all(sum(Tq.row(i)) == q + 1 for i in range(H))
    Mf = np.array(Mq.numpy(dtype=float)); Tf = np.array(Tq.numpy(dtype=float))
    S_ = (Mf / usq[None, :]) / usq[:, None]
    ev = np.linalg.eigvalsh(0.5 * (S_ + S_.T)); f = 4 * q - ev ** 2
    npos, nneg = int(np.sum(f > 0)), int(np.sum(f < 0)); marg = float(np.min(np.abs(f)))
    iph = int(np.argmax(np.abs(ev))); lam_ph = float(ev[iph]); second = float(np.sort(np.abs(ev))[-2])
    chi = Tq.charpoly(); Rg = chi.parent(); x = Rg.gen()
    prod = chi * chi(-x) * (-1) ** H; cf = prod.list()
    Gp = Rg([cf[i] for i in range(0, len(cf), 2)])                       # G(y) = prod (y - lambda_i^2)
    cnt = 0
    for (g, m) in Gp.squarefree_decomposition(): cnt += int(m) * int(g.number_of_roots_in_interval(0, 4 * q))
    exact_nz = bool(Gp(4 * q) != 0)
    # pen_q as a quadratic-form matrix on coordinate vectors: x^T Pq y with Pq = diag(u)^-1 (4q - T_q^2), symmetric
    Pq = (np.diag(1.0 / uf) @ (4 * q * np.eye(H) - Tf @ Tf)); asym = float(np.max(np.abs(Pq - Pq.T))); Pq = 0.5 * (Pq + Pq.T)
    pen[q] = Pq
    r = dict(sym=sym, rows_sum=bool(rows1), inertia_numeric=(npos, H - npos - nneg, nneg), margin=marg, photon_eig=lam_ph, second_abs=second, ramanujan=2 * math.sqrt(q),
             exact_count_lambda2_le_4q=cnt, exact_G4q_nonzero=exact_nz, pen_asymmetry=asym)
    pen_info[q] = r
    log("   l = %d: M_l = T_l diag(u) symmetric %s, T_l 1 = (l+1) 1 %s; inertia numeric %s (margin min|4l - lambda^2| %.4g); photon eigenvalue %.6f, next |lambda| %.6f < 2 sqrt l = %.6f; exact Sturm: #{lambda^2 < 4l} = %d of %d, G(4l) != 0: %s" % (
        q, sym, rows1, r['inertia_numeric'], marg, lam_ph, second, 2 * math.sqrt(q), cnt, H, exact_nz))
    pencil_ok = pencil_ok and sym and rows1 and r['inertia_numeric'] == (H - 1, 0, 1) and cnt == H - 1 and exact_nz and lam_ph > 2 * math.sqrt(q) > second
okr["(1) pencil at 5003: M_l = T_l diag(u) symmetric, T_l 1 = (l+1) 1, inertia (H - 1, 0, 1) = (417, 0, 1) numerically and by an exact Sturm count at l = 2, 3; photon eigenvalue l + 1 > 2 sqrt l > every other |lambda| (z = 0); Eichler mass (p-1)/24"] = bool(pencil_ok and mass_ok and H == 418)
info['pencil'] = pen_info

# (A') Sylvester / Weyl on pen_2 (real symmetric P2)
log("(A') Sylvester / Weyl on pen_2: explicit vectors for a Q with n_- <= 1; Weyl distances")
P2 = pen[2]; wP, UP = np.linalg.eigh(P2)
assert int(np.sum(wP < 0)) == 1 and int(np.sum(wP > 0)) == H - 1
Rm = np.sqrt(np.abs(wP))[:, None] * UP.T                                 # P2 = Rm^T J Rm
Jd = np.where(wP < 0, -1.0, 1.0); ineg = int(np.argmin(wP)); ipos = [i for i in range(H) if i != ineg]
Rinv = np.linalg.inv(Rm)
def gram_of(V): return V.T @ P2 @ V
def vec_for(Q, allow_neg):
    """explicit V (H x m) with V^T P2 V = Q, for Q symmetric with n_-(Q) <= 1 (allow_neg) / Q >= 0 (photon-free: no component on the negative direction)."""
    s, E = np.linalg.eigh(Q); m = len(s); X = np.zeros((H, m))
    k = 0
    for i in range(m):
        if s[i] > 0:
            X[ipos[k], :] = math.sqrt(s[i]) * E[:, i]; k += 1
        elif s[i] < 0:
            assert allow_neg and (np.sum(s < 0) == 1), "n_-(Q) > 1"
            X[ineg, :] = math.sqrt(-s[i]) * E[:, i]
    return Rinv @ X
def rand_orth(m): return np.linalg.qr(rng.standard_normal((m, m)))[0]
m = 6; Eo = rand_orth(m)
s_good = np.array([-3.0, 0.5, 1.0, 2.0, 4.0, 9.0]); Qg = Eo @ np.diag(s_good) @ Eo.T                     # n_- = 1
s_psd = np.array([0.1, 0.5, 1.0, 2.0, 4.0, 9.0]); Qp = Eo @ np.diag(s_psd) @ Eo.T                        # Q > 0
s_bad = np.array([-30.0, -2.0, 0.5, 1.0, 4.0, 9.0]); Qb = Eo @ np.diag(s_bad) @ Eo.T                     # n_- = 2
Vg = vec_for(Qg, True); res_g = float(np.max(np.abs(gram_of(Vg) - Qg)) / np.max(np.abs(Qg)))
Vp = vec_for(Qp, False); res_p = float(np.max(np.abs(gram_of(Vp) - Qp)) / np.max(np.abs(Qp)))
# photon-free vec: its coordinates on the negative eigen-direction of pen_2 vanish: (Rm V)[ineg] = 0
pf_comp = float(np.max(np.abs((Rm @ Vp)[ineg])))
# nearest Gram to Qb with n_- <= 1: raise the second negative eigenvalue to 0; spectral-norm distance = -lambda_2
sn = np.sort(s_bad); Qb_near = Eo @ np.diag(np.where(s_bad == sn[1], 0.0, s_bad)) @ Eo.T
Vn = vec_for(Qb_near, True); d_att = float(np.linalg.norm(Qb - gram_of(Vn), 2)); bound2 = -sn[1]
# photon-free nearest: project onto PSD, distance = -lambda_1
Qb_pf = Eo @ np.diag(np.maximum(s_bad, 0.0)) @ Eo.T; Vpf = vec_for(Qb_pf, False); d_att_pf = float(np.linalg.norm(Qb - gram_of(Vpf), 2)); bound1 = -sn[0]
dmin = np.inf; dmin_pf = np.inf
for _ in range(2000):
    V = rng.standard_normal((H, m)) * rng.choice([0.01, 0.1, 1.0, 10.0]); dmin = min(dmin, float(np.linalg.norm(Qb - gram_of(V), 2)))
    X = rng.standard_normal((H, m)) * rng.choice([0.01, 0.1, 1.0, 10.0]); X[ineg, :] = 0.0; Vc = Rinv @ X; dmin_pf = min(dmin_pf, float(np.linalg.norm(Qb - gram_of(Vc), 2)))
log("   Q with n_- = 1: V^T pen_2 V = Q to %.1e (relative); Q > 0: photon-free V, Gram = Q to %.1e, photon component of V: %.1e" % (res_g, res_p, pf_comp))
log("   Q with eigenvalues (-30, -2, ...): nearest Gram (n_- <= 1) at spectral distance %.12g = -lambda_2 = %.12g; photon-free nearest %.12g = -lambda_1 = %.12g; min over 2000 random vec: %.6g (>= %.6g), photon-free random: %.6g (>= %.6g)" % (
    d_att, bound2, d_att_pf, bound1, dmin, bound2, dmin_pf, bound1))
okr["(2) Sylvester / Weyl on pen_2 at 5003: Q with n_- <= 1 is the Gram of explicit vec (relative residual <= 1e-8), Q > 0 the Gram of photon-free vec; for Q with n_- = 2 the bound -lambda_2 (photon-free: -lambda_1) is attained by the constructed nearest Gram (to 1e-8 relative) and not undercut by 2000 random vec"] = bool(
    res_g < 1e-8 and res_p < 1e-8 and pf_comp < 1e-8 and abs(d_att - bound2) < 1e-8 * bound2 and abs(d_att_pf - bound1) < 1e-8 * bound1 and dmin >= bound2 * (1 - 1e-12) and dmin_pf >= bound1 * (1 - 1e-12))
info['weyl'] = dict(res_n_le_1=res_g, res_psd=res_p, photon_component=pf_comp, attained=d_att, bound_lambda2=bound2, attained_pf=d_att_pf, bound_lambda1=bound1, min_random=dmin, min_random_pf=dmin_pf)

# (A'') the rows dictionary: Brandt-direct pencil Gram of the Hecke orbit against the cached rows
log("(A'') direct pencil Gram of T(m) P_r, m <= 12, against the cached rows")
d5 = json.load(open(BR + "data_%d.json" % p)); xs = d5["CM"]; NMAXc = d5["NMAX"]
assert d5["H"] == H and all(int(d5["units"][b]) == int(u[b]) for b in range(H)) and len(set(xs)) == 3
NG = 12
cells = sorted(set(xs))
th = {}
tq = time.time()
for a in cells:
    for b in range(H):
        th[(a, b)] = [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(NG + 1)]
log("   %d theta columns to n = %d (%.1fs)" % (len(th), NG, time.time() - tq))
Mc = np.zeros((NG + 1, H, 3))
for k, a in enumerate(xs):
    for b in range(H): Mc[:, b, k] = th[(a, b)][:NG + 1]
Zr = np.load(BR + "rows_%d.npz" % p)
Grows = {0: Zr["G"][0][0].real.copy(), 1: Zr["G"][1][1].real.copy()}
w3 = complex(-0.5, math.sqrt(3) / 2)
Tf2 = np.array(T[2].numpy(dtype=float)); Tf3 = np.array(T[3].numpy(dtype=float)); Tl = {2: Tf2, 3: Tf3}
def divs(n): return [d for d in range(1, int(n ** 0.5) + 1) if n % d == 0 for d in ((d, n // d) if d * d != n else (d,))]
def gram_rows(Gr, ms, ns, ell):
    Mx = np.zeros((len(ms), len(ns)))
    for i, m_ in enumerate(ms):
        for j, n_ in enumerate(ns):
            g = gcd(m_, n_); tot = 0.0
            for d in divs(g):
                k = m_ * n_ // (d * d)
                if ell is None: tot += d * Gr[k]
                else:
                    l2 = ell * ell; inner = 3 * ell * Gr[k]
                    for e in divs(gcd(l2, k)): inner -= e * Gr[l2 * k // (e * e)]
                    tot += d * inner
            Mx[i, j] = tot
    return Mx
ns = list(range(1, NG + 1)); dict_dev = {}
uinv = 1.0 / uf
for r_ in (0, 1):
    chi_ = np.array([w3 ** (r_ * k) for k in range(3)])
    V = np.zeros((H, NG), dtype=complex)
    for n_ in ns: V[:, n_ - 1] = Mc[n_] @ chi_                          # B(n) P_r~ = M(n) P_r
    DV = V * uinv[:, None]; Eg = V.conj().T @ DV
    dev_ip = float(np.max(np.abs(Eg - gram_rows(Grows[r_], ns, ns, None))) / np.max(np.abs(Eg)))
    dict_dev['row%d ip' % r_] = dev_ip
    for q in (2, 3):
        TV = Tl[q] @ V; Pg = 4 * q * Eg - TV.conj().T @ (TV * uinv[:, None])
        # the rows formula for l = 3 needs indices up to l^2 (NG^2/1): within NMAXc
        dev = float(np.max(np.abs(Pg - gram_rows(Grows[r_], ns, ns, q))) / np.max(np.abs(Pg)))
        dict_dev['row%d pen%d' % (r_, q)] = dev
log("   max relative deviation direct vs rows (m, n <= %d): %s" % (NG, {k: "%.1e" % v for k, v in dict_dev.items()}))
okr["(3) rows dictionary: the Brandt-direct ip and pen_l (l = 2, 3) Gram of T(m) P_r (r = 0, 1; m, n <= 12) equals the integer combination of the cached rows to <= 1e-9 relative"] = bool(max(dict_dev.values()) < 1e-9)
info['dictionary_deviation'] = dict_dev

# ============================ (B) the row extension ============================
log("(B) theta-series extension of the rows to n = 20000; gate against the cache (NMAX = %d)" % NMAXc)
NNEW = 20000
pairs = sorted(set((max(a, b), min(a, b)) for a in cells for b in cells)); thx = {}
tq = time.time()
for (a, b) in pairs: thx[(a, b)] = [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(NNEW + 1)]
Mx = np.array([[[thx[(max(a, b), min(a, b))][n] for b in xs] for a in xs] for n in range(NNEW + 1)], dtype=np.int64)
gate_M = bool(np.array_equal(Mx[:NMAXc + 1], np.array(d5["M"], dtype=np.int64)))
def pair_exact(r, s, perm=(0, 1, 2)):
    c = np.zeros((NNEW + 1, 3), dtype=np.int64)
    for a in range(3):
        for b in range(3):
            k = (-r * a + s * perm[b]) % 3
            c[:, k] += Mx[:, a, b]
    return c[:, 0] - c[:, 2], c[:, 1] - c[:, 2]
FIX = 0; f_ = FIX; o_ = [i for i in range(3) if i != f_]; perm = [0, 0, 0]; perm[f_] = f_; perm[o_[0]] = o_[1]; perm[o_[1]] = o_[0]
ext = {}
for r in range(3):
    X_, Y_ = pair_exact(r, r); ext["G%d%d" % (r, r)] = X_ + Y_ * w3
    X_, Y_ = pair_exact(r, r, perm); ext["D_r%d" % r] = X_ + Y_ * w3
g1 = bool(np.array_equal(ext["G11"][:NMAXc + 1], Zr["G"][1][1])); g0 = bool(np.array_equal(ext["G00"][:NMAXc + 1], Zr["G"][0][0]))
gd = bool(np.array_equal(ext["D_r1"][:NMAXc + 1], Zr["D_f%d_r1" % FIX])); gd0 = bool(np.array_equal(ext["D_r0"][:NMAXc + 1], Zr["D_f%d_r0" % FIX]))
S_ext = ext["G11"].real; nn = np.arange(NNEW + 1); dn = np.zeros(NNEW + 1)
for d_ in range(1, NNEW + 1): dn[d_::d_] += 1
rat = np.abs(S_ext[2:]) / (dn[2:] * np.sqrt(nn[2:]) * S_ext[1]); deligne = float(rat.max())
log("   theta to %d (%.1fs); gate: M(n) = cache on n <= %d: %s; rows S(eta) %s, P_0 row %s, D(eta) %s, D(P_0) %s; imaginary part of D(eta) max %.1e; extended eta row Deligne ratio max %.4f (n = %d)" % (
    NNEW, time.time() - tq, NMAXc, gate_M, g1, g0, gd, gd0, float(np.abs(ext["D_r1"].imag).max()), deligne, int(np.argmax(rat)) + 2))
okr["(4) row extension to n = 20000 by the theta series of the three CM cells reproduces the cache exactly on n <= 7560 (M(n), S eta, P_0 row, D eta, D P_0), real D, and the extended eta row has Deligne ratio <= 0.2"] = bool(gate_M and g1 and g0 and gd and gd0 and float(np.abs(ext["D_r1"].imag).max()) == 0.0 and deligne <= 0.2)
info['extension'] = dict(NNEW=NNEW, gate_M=gate_M, S=g1, P0=g0, D=gd, D0=gd0, deligne=deligne)
Dext = ext["D_r1"].real.copy(); Dext[0] = 0
assert int(np.nonzero(Dext)[0][0]) == N0

# ============================ (C) the Weil side at a = L/8 ============================
log("(C) Weil side at p = %d, a = L/8 = %.5f (support |w| < a), cosine M = 16 and thesis M = 6" % (p, AA))
FZ = json.load(open(RC + "2026-10-25_dual_remainder/farzeros_5003_all.json")); farz = [(z['w_re'], z['w_im']) for z in FZ['zeros']]
sp = Span(AA); Pc = dualfree_pieces(sp, p, N0)
Qeta = Pc['arch108'] - 2 * Pc['comb_eta1']
t1 = time.time(); cD5, inf5 = combD_cs(sp, p, Dext, farz, X=5.0, DT=0.01); log("   comb_D^rem by contour shift at X = 5: %d far zeros subtracted, %.1fs, min |1 + R| %.3g, terms %d" % (inf5['nzeros'], time.time() - t1, inf5['min_den'], inf5['nterms']))
t1 = time.time(); cD6, inf6 = combD_cs(sp, p, Dext, farz, X=6.0, DT=0.02); log("   comb_D^rem by contour shift at X = 6: %d far zeros subtracted, %.1fs" % (inf6['nzeros'], time.time() - t1))
def qlev(cD): return Pc['arch108'] + math.log(p / 108) * Pc['A0'] + Pc['Gamma'] - Pc['comb_eta1'] - Pc['logN0'] * Pc['A0'] - cD
Q5 = qlev(cD5); Q6 = qlev(cD6); cond = Pc['cond']
Wc = {}
for spn, idx in SPANS.items():
    A0 = sub(sp.A0, idx)
    ee = gen_eig(sub(Qeta, idx), A0); e5 = gen_eig(sub(Q5, idx), A0); e6 = gen_eig(sub(Q6, idx), A0)
    sh = np.abs(e5 - e6); resv = np.abs(e5) > 10 * sh + 1e-12
    nneg = int(np.sum(resv & (e5 < 0))); npos = int(np.sum(resv & (e5 > 0))); nun = int(np.sum(~resv))
    negs = [float(x) for x in e5[e5 < 0]]
    R_ = sub(Q5 - Qeta, idx); nR = float(np.max(np.abs(gen_eig(R_, A0)))); nc = float(np.max(np.abs(gen_eig(cond * A0, A0))))
    Wc[spn] = dict(Qeta_inertia=inertia(ee, 1e-12 * np.max(np.abs(ee))), Qeta_lmin=float(ee[0]), kappa=nneg, unresolved=nun, negatives=negs, shifts_on_negatives=[float(s) for s, x in zip(sh, e5) if x < 0],
                   smallest_positive=float(e5[e5 > 0][0]) if np.any(e5 > 0) else None, X5_vs_X6_max=float(np.max(sh)), norm_R=nR, cond_norm=nc, hyp_true=bool(nneg <= 1), defect_any=max(0.0, -float(e5[1])), defect_photonfree=max(0.0, -float(e5[0])))
    log("   %-6s Q_eta inertia %s lambda_min %.4g | Q_level kappa = %d (unresolved %d) negatives %s (X5 vs X6 shifts %s), smallest positive %.4g | ||R_level|| %.4g, ||cond A0|| %.4g (log(p/108N0) = %.5f) | hypothesis (kappa <= 1) %s, minimal defect any vec %.4g, photon-free %.4g" % (
        spn, Wc[spn]['Qeta_inertia'], Wc[spn]['Qeta_lmin'], nneg, nun, ["%.6g" % x for x in negs], ["%.1e" % s for s in Wc[spn]['shifts_on_negatives']], Wc[spn]['smallest_positive'] or 0, nR, nc, cond,
        "TRUE" if nneg <= 1 else "FALSE", Wc[spn]['defect_any'], Wc[spn]['defect_photonfree']))
cs_ok = all(Wc[s]['X5_vs_X6_max'] < 1e-6 * max(1.0, abs(Wc[s]['negatives'][0]) if Wc[s]['negatives'] else 1.0) + 1e-8 for s in Wc)
okr["(5) a = L/8 at 5003: Q_eta positive definite on both spans (lambda_min about 1.96 / 2.01); the contour shifts at X = 5 and X = 6 agree on every eigenvalue to 1e-6 relative to the largest negative; the conductor term has norm 0.01449 (log(p/108N0) = -0.01449)"] = bool(
    all(Wc[s]['Qeta_inertia'][2] == 0 and Wc[s]['Qeta_inertia'][1] == 0 and 1.9 < Wc[s]['Qeta_lmin'] < 2.1 for s in Wc) and cs_ok and abs(cond + 0.01449) < 2e-5 and all(abs(Wc[s]['cond_norm'] - 0.01449) < 2e-5 for s in Wc))
okr["(6) a = L/8 at 5003, Q_level: cosine span kappa = 2 (negatives -55.137, -2.3039 to 1e-3 relative), thesis span kappa = 0 (smallest eigenvalue 2.01); so the Lean hypothesis (some vec; kappa <= 1) is FALSE on the cosine span with minimal defect 2.304 over every l and vec (photon-free: 55.14) and TRUE on the thesis span (defect 0); ||R_level|| = 147.6 cosine / 1.85 thesis"] = bool(
    Wc['cos']['kappa'] == 2 and Wc['cos']['unresolved'] == 0 and abs(Wc['cos']['negatives'][0] + 55.137) < 1e-3 * 55.137 and abs(Wc['cos']['negatives'][1] + 2.3039) < 1e-3 * 2.3039 and (not Wc['cos']['hyp_true']) and abs(Wc['cos']['defect_any'] - 2.3039) < 2.4e-3
    and Wc['thesis']['kappa'] == 0 and Wc['thesis']['unresolved'] == 0 and Wc['thesis']['smallest_positive'] > 2.0 and Wc['thesis']['hyp_true'] and abs(Wc['cos']['norm_R'] - 147.6) < 0.2 and abs(Wc['thesis']['norm_R'] - 1.85) < 0.01)
info['weil_L8'] = Wc

for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
ident = all(okr.values())
try: gitc = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
except Exception: gitc = "?"
json.dump(dict(rule=okr, cheap_part_holds=bool(ident), info=info, sage=version(), python=platform.python_version(), numpy=np.__version__, machine=platform.platform(), git_commit=gitc, seconds=time.time() - T0),
          open(os.path.join(OUT, "link5_rule.json"), "w"), indent=1, default=float)
print("CHEAP PART at p = 5003: %s ; registered P1 at a = L/2, L/4 and the second evaluation, P2 (fixed support at 20021, 50021), P3 (refinements), P4: not decided here (agent's scripts; the receipt's RESULTS.md)" % (
    "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_)))
