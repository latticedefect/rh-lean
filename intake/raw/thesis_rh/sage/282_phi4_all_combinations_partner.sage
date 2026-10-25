"""
282_phi4_all_combinations_partner.sage (2026-09-02, registered 2026-09-02ss) -- bring
candidate A (Q_J + kappa_A*arch(L), kappa_A = n_s0/(n_A+n_F+n_s0) = 3/8) back and test all
seven nonempty subsets of {A, B, C} (B: beta*Q_E, beta=3/4; C: gamma*G, gamma=2) added to
Q_J, plus the raw Q_J, plus the 5/12 variants on the subsets containing B or C (as in 278b's
F2/F3), on the SAME 132 loaded cells as 278b (44 primes x L in {4,5,6}, no recomputation of
any Brandt/Hecke data). Also runs the partner diagnostic: least-squares fit of (form-W)(p) =
a(L) + b(L)*log(p), compared to -arch(L) (the archimedean piece) and to -1/pi (W1's level
channel, 277/2026-09-02ff: delta_p^pm(r) -> -(log p)/pi).

Run: sage -python sage/282_phi4_all_combinations_partner.sage  (single process, no @parallel;
arithmetic on 132 loaded cells + 3 mpmath quad evaluations for arch(L); no BrandtModule/
hecke_matrix calls -- well under 10 min).

Sources reused verbatim:
- sage/_out/278b_phi4_combinations_extended_tower.jsonl: the 132 (p, L) cells (Q_J, Q_E, G,
  W, is_golden_census) -- loaded, not recomputed.
- sage/278_phi4_scalar_sector_witness.sage: the window-analytics loop (Acorr, ghat, the
  mpmath-digamma arch(L) integral, M0, comb, W) -- reused verbatim (pure Python/mpmath here,
  no Sage-only factor()/sigma() calls, since this script runs under `sage -python`; prime-
  power detection for comb(L) is done by trial division, matching Sage's len(factor(n))==1
  test exactly for n up to a few hundred).
- sage/_out/277_witness_archimedean_sector.json: the level channel normalization
  delta_p^pm(r) -> -(log p)/pi (W1, 2026-09-02ff/ll) used as the b(L) partner reference.

Field content (BTV, Ch4 script 45 sec 5 / Ch16 253): (n_A,n_F,n_s1,n_s0)=(12,48,0,36).
kappa_A = n_s0/(n_A+n_F+n_s0) = 3/8; beta = n_s0/n_F = 3/4 (candidate B's original
coefficient); gamma = 2 (candidate C's original coefficient); FIVE_TWELFTHS = 5/12 (233's Q5
rescale, reused as a coefficient dial on beta or gamma, never both at once, exactly as 278b's
F2 (beta*5/12) and F3 (gamma*5/12)).

Predictions REGISTERED before this run (ledger 2026-09-02ss, verbatim):
  P-282-a: some combination containing A is nonneg >= 40/44 at every L.
  P-282-b: for F1 (=BC) the slope b is within 30% of a constant multiple of -1/pi across L,
           i.e. the drift IS the level channel.
  P-282-c: adding the A-term lowers corr(p, Q-W) below 0.3 at some L.
  Falsifier: no combination containing A improves either the nonneg count or the correlation
           over F1 at any L.
"""
import json, os, math
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

CELLS_PATH = os.path.join(OUTDIR, "278b_phi4_combinations_extended_tower.jsonl")
JL = os.path.join(OUTDIR, "282_phi4_all_combinations_partner.jsonl")
OUT = os.path.join(OUTDIR, "282_phi4_all_combinations_partner.json")
STDOUT_TXT = os.path.join(OUTDIR, "282_phi4_all_combinations_partner.stdout.txt")

import time
T0 = time.time()

# ---- coefficients (registered, field-content provenance) ----
n_A, n_F, n_s1, n_s0 = 12, 48, 0, 36
KAPPA_A = float(n_s0) / float(n_A + n_F + n_s0)   # 3/8
BETA_B = float(n_s0) / float(n_F)                  # 3/4
GAMMA_C = 2.0
FIVE_TWELFTHS = 5.0 / 12.0                         # 233's Q5 rescale

# ---- window analytics reused verbatim from 278/278b (pure Python/mpmath, no Sage factor()) ----

def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L - t) / 2.0) + ((L - t) / 2.0) * cosh(t / 2.0)

def ghat(tau, L):
    from mpmath import sin as msin, cos as mcos
    a = 0.5
    num = a * sinh(a * L / 2.0) * float(mcos(tau * L / 2.0)) + tau * cosh(a * L / 2.0) * float(msin(tau * L / 2.0))
    return 2.0 * num / (a * a + tau * tau)

def prime_power_log(n):
    """Return log(p) if n = p^k for a prime p (k>=1), else None.
    Trial-division equivalent of Sage's len(factor(n)) == 1, for n up to a few hundred."""
    if n < 2:
        return None
    m = n
    p = None
    d = 2
    while d * d <= m:
        if m % d == 0:
            p = d
            while m % d == 0:
                m //= d
            break
        d += 1
    if p is None:
        return mlog(n)          # n itself prime
    return mlog(p) if m == 1 else None

win = {}
for L in [4.0, 5.0, 6.0]:
    X = exp(L)
    M0 = L / 2.0 + sinh(L / 2.0)

    def integrand(tau, L=L):
        tt = float(tau)
        k = float(digamma(mpc(0.25, tt / 2.0)).real) - mlog(mpi)
        return ghat(tt, L) ** 2 * k

    arch = float(mpquad(integrand, [0, 2, 5, 20, 100, 1000, 10000, 100000])) / mpi
    pole = 2.0 * M0 * M0
    P = pole + arch
    comb = 0.0
    n = 2
    while n <= X:
        lp = prime_power_log(n)
        if lp is not None:
            comb += lp * Acorr(mlog(n), L) / msqrt(n)
        n += 1
    W = P - 2.0 * comb
    win[L] = dict(M0=float(M0), arch=float(arch), pole=float(pole), comb=float(comb), W=float(W))
    print("L=%.0f  M0=%.6f  arch=%.6f  pole=%.6f  comb=%.6f  W=%.6f" %
          (L, M0, arch, pole, comb, W), flush=True)

# ---- load the 132 cells (no recomputation of Brandt/Hecke data) ----
cells = [json.loads(line) for line in open(CELLS_PATH)]
assert len(cells) == 132, "expected 132 cells, got %d" % len(cells)
n_primes = len(set(c["p"] for c in cells))
n_golden = len(set(c["p"] for c in cells if c["is_golden_census"]))
print("loaded %d cells, %d distinct primes, %d golden-census" % (len(cells), n_primes, n_golden), flush=True)

# sanity: W(L) from the reused window loop must match the loaded cells' W field
for L in [4.0, 5.0, 6.0]:
    w_loaded = [c["W"] for c in cells if c["L"] == L][0]
    diff = abs(w_loaded - win[L]["W"])
    print("  L=%.0f  W(loaded)=%.9f  W(recomputed)=%.9f  diff=%.2e" %
          (L, w_loaded, win[L]["W"], diff), flush=True)
    assert diff < 1e-6, "W mismatch at L=%.0f" % L

# ---- the 16 forms ----
# base subsets of {A,B,C} (7) + raw Q_J (1) = 8 primary forms
# 5/12 variants on subsets containing B (beta*5/12) or C (gamma*5/12): 4 + 4 = 8 variant forms
def make_forms(QJ, QE, G, arch):
    return {
        "raw":       QJ,
        "A":         QJ + KAPPA_A * arch,
        "B":         QJ + BETA_B * QE,
        "C":         QJ + GAMMA_C * G,
        "AB":        QJ + KAPPA_A * arch + BETA_B * QE,
        "AC":        QJ + KAPPA_A * arch + GAMMA_C * G,
        "BC":        QJ + BETA_B * QE + GAMMA_C * G,                         # = 278b's F1
        "ABC":       QJ + KAPPA_A * arch + BETA_B * QE + GAMMA_C * G,
        "B_b512":    QJ + BETA_B * FIVE_TWELFTHS * QE,
        "AB_b512":   QJ + KAPPA_A * arch + BETA_B * FIVE_TWELFTHS * QE,
        "BC_b512":   QJ + BETA_B * FIVE_TWELFTHS * QE + GAMMA_C * G,          # = 278b's F2
        "ABC_b512":  QJ + KAPPA_A * arch + BETA_B * FIVE_TWELFTHS * QE + GAMMA_C * G,
        "C_g512":    QJ + GAMMA_C * FIVE_TWELFTHS * G,
        "AC_g512":   QJ + KAPPA_A * arch + GAMMA_C * FIVE_TWELFTHS * G,
        "BC_g512":   QJ + BETA_B * QE + GAMMA_C * FIVE_TWELFTHS * G,          # = 278b's F3
        "ABC_g512":  QJ + KAPPA_A * arch + BETA_B * QE + GAMMA_C * FIVE_TWELFTHS * G,
    }

FORM_NAMES = ["raw", "A", "B", "C", "AB", "AC", "BC", "ABC",
              "B_b512", "AB_b512", "BC_b512", "ABC_b512",
              "C_g512", "AC_g512", "BC_g512", "ABC_g512"]
FORMS_WITH_A = ["A", "AB", "AC", "ABC", "AB_b512", "AC_g512", "ABC_b512", "ABC_g512"]

# attach every form's value to every cell
for c in cells:
    forms = make_forms(c["Q_J"], c["Q_E"], c["G"], win[c["L"]]["arch"])
    c["_forms"] = forms

open(JL, "w").close()
table = {}   # table[form][str(L)] = row dict
for L in [4.0, 5.0, 6.0]:
    rows_L = [c for c in cells if c["L"] == L]
    ps_all = np.array([c["p"] for c in rows_L], dtype=float)
    logps_all = np.log(ps_all)
    rows_g = [c for c in rows_L if c["is_golden_census"]]
    ps_g = np.array([c["p"] for c in rows_g], dtype=float)
    logps_g = np.log(ps_g)
    Wv = win[L]["W"]
    for form in FORM_NAMES:
        vals_all = np.array([c["_forms"][form] for c in rows_L], dtype=float)
        resid_all = vals_all - Wv
        vals_g = np.array([c["_forms"][form] for c in rows_g], dtype=float)
        resid_g = vals_g - Wv

        n_nonneg_all = int(np.sum(vals_all >= -1e-9))
        n_nonneg_g = int(np.sum(vals_g >= -1e-9))
        corr_all = float(np.corrcoef(ps_all, resid_all)[0, 1]) if len(ps_all) > 1 else float("nan")
        corr_g = float(np.corrcoef(ps_g, resid_g)[0, 1]) if len(ps_g) > 1 else float("nan")
        mean_abs_rel_all = float(np.mean(np.abs(resid_all)) / abs(Wv))
        mean_abs_rel_g = float(np.mean(np.abs(resid_g)) / abs(Wv))
        mean_resid_all = float(np.mean(resid_all))
        mean_resid_g = float(np.mean(resid_g))

        # partner diagnostic: least-squares fit resid(p) = a + b*log(p), all 44 primes
        A_mat = np.vstack([np.ones_like(logps_all), logps_all]).T
        coef, res_ss, rank, sv = np.linalg.lstsq(A_mat, resid_all, rcond=None)
        a_fit, b_fit = float(coef[0]), float(coef[1])
        pred = A_mat @ coef
        ss_res = float(np.sum((resid_all - pred) ** 2))
        ss_tot = float(np.sum((resid_all - np.mean(resid_all)) ** 2))
        R2 = float(1.0 - ss_res / ss_tot) if ss_tot > 0 else float("nan")
        arch_L = win[L]["arch"]
        a_over_negarch = float(a_fit / (-arch_L)) if arch_L != 0 else None
        b_over_neg_invpi = float(b_fit / (-1.0 / mpi))

        row = dict(form=form, L=float(L), n_total=len(rows_L), n_golden=len(rows_g),
                   n_nonneg_all=n_nonneg_all, n_nonneg_golden=n_nonneg_g,
                   corr_p_resid_all=corr_all, corr_p_resid_golden=corr_g,
                   mean_abs_resid_over_W_all=mean_abs_rel_all, mean_abs_resid_over_W_golden=mean_abs_rel_g,
                   mean_resid_all=mean_resid_all, mean_resid_golden=mean_resid_g,
                   a_fit=a_fit, b_fit=b_fit, R2_fit=R2,
                   arch_L=float(arch_L), pole_L=float(win[L]["pole"]), comb_L=float(win[L]["comb"]),
                   W_L=float(Wv),
                   a_over_negarch=a_over_negarch, b_over_neg_invpi=b_over_neg_invpi,
                   neg_inv_pi=float(-1.0 / mpi))
        table.setdefault(form, {})[str(L)] = row
        with open(JL, "a") as f:
            f.write(json.dumps(row) + "\n")
        print("form=%-10s L=%.0f  nonneg=%2d/%2d(g%2d/%2d)  corr=%+.3f(g%+.3f)  "
              "mean|r|/W=%7.3f  a=%+8.3f b=%+8.4f R2=%.3f  a/-arch=%+.3f b/(-1/pi)=%+.3f" %
              (form, L, n_nonneg_all, len(rows_L), n_nonneg_g, len(rows_g), corr_all, corr_g,
               mean_abs_rel_all, a_fit, b_fit, R2, a_over_negarch if a_over_negarch is not None else float("nan"),
               b_over_neg_invpi), flush=True)

# ---- prediction verdicts (EXACTLY as registered, ledger 2026-09-02ss) ----
L_LIST = [4.0, 5.0, 6.0]

# P-282-a: some combination containing A is nonneg >= 40/44 at every L.
a_candidates = {}
for form in FORMS_WITH_A:
    ok_every_L = all(table[form][str(L)]["n_nonneg_all"] >= 40 for L in L_LIST)
    a_candidates[form] = dict(
        nonneg_by_L={str(L): table[form][str(L)]["n_nonneg_all"] for L in L_LIST},
        n_total=table[form][str(4.0)]["n_total"],
        passes_every_L=bool(ok_every_L))
P_282_a = any(v["passes_every_L"] for v in a_candidates.values())

# P-282-b: for F1 (=BC) the slope b is within 30% of a constant multiple of -1/pi across L.
b_F1 = {L: table["BC"][str(L)]["b_over_neg_invpi"] for L in L_LIST}
b_vals = list(b_F1.values())
b_mean = float(np.mean(b_vals))
b_max_dev_frac = float(max(abs(v - b_mean) / abs(b_mean) for v in b_vals)) if b_mean != 0 else float("inf")
P_282_b = bool(b_max_dev_frac <= 0.30)

# P-282-c: adding the A-term lowers corr(p, Q-W) below 0.3 at some L (all-primes corr, |corr|).
c_hits = []
for form in FORMS_WITH_A:
    for L in L_LIST:
        corr = table[form][str(L)]["corr_p_resid_all"]
        if abs(corr) < 0.3:
            c_hits.append(dict(form=form, L=float(L), corr=float(corr)))
P_282_c = len(c_hits) > 0

# Falsifier: no combination containing A improves either the nonneg count or the correlation
# over F1 at any L. "Improves" = strictly higher nonneg count, or strictly lower |corr|,
# compared to F1 (=BC) at the SAME L, all-primes basis (matching the criteria used in P-282-a/c
# and in 2026-09-02rr's F1 verdict).
improvements = []
for form in FORMS_WITH_A:
    for L in L_LIST:
        row_f = table[form][str(L)]
        row_F1 = table["BC"][str(L)]
        improves_nonneg = row_f["n_nonneg_all"] > row_F1["n_nonneg_all"]
        improves_corr = abs(row_f["corr_p_resid_all"]) < abs(row_F1["corr_p_resid_all"])
        if improves_nonneg or improves_corr:
            improvements.append(dict(form=form, L=float(L),
                                      nonneg_form=row_f["n_nonneg_all"], nonneg_F1=row_F1["n_nonneg_all"],
                                      improves_nonneg=bool(improves_nonneg),
                                      corr_form=row_f["corr_p_resid_all"], corr_F1=row_F1["corr_p_resid_all"],
                                      improves_corr=bool(improves_corr)))
FALSIFIER_FIRES = len(improvements) == 0

predictions = dict(
    P_282_a=dict(statement="some combination containing A is nonneg >= 40/44 at every L",
                  verdict="PASS" if P_282_a else "FAIL",
                  candidates=a_candidates),
    P_282_b=dict(statement="for F1 (=BC) the slope b is within 30% of a constant multiple of -1/pi across L",
                  verdict="PASS" if P_282_b else "FAIL",
                  b_over_neg_invpi_by_L={str(L): b_F1[L] for L in L_LIST},
                  mean=b_mean, max_dev_frac=b_max_dev_frac, threshold=0.30),
    P_282_c=dict(statement="adding the A-term lowers corr(p, Q-W) below 0.3 at some L",
                  verdict="PASS" if P_282_c else "FAIL",
                  hits=c_hits),
    falsifier=dict(statement="no combination containing A improves either the nonneg count or the correlation over F1 at any L",
                    fires=bool(FALSIFIER_FIRES),
                    improvements_found=improvements),
)

print("\n=== PREDICTION VERDICTS (registered 2026-09-02ss, no threshold adjustment) ===", flush=True)
print("P-282-a [%s]: %s" % (predictions["P_282_a"]["verdict"], predictions["P_282_a"]["statement"]), flush=True)
for form, v in a_candidates.items():
    print("    %-10s nonneg_by_L=%s  passes_every_L=%s" % (form, v["nonneg_by_L"], v["passes_every_L"]), flush=True)
print("P-282-b [%s]: %s" % (predictions["P_282_b"]["verdict"], predictions["P_282_b"]["statement"]), flush=True)
print("    b/(-1/pi) by L: %s  mean=%.4f  max_dev_frac=%.4f (threshold 0.30)" %
      ({str(L): round(b_F1[L], 4) for L in L_LIST}, b_mean, b_max_dev_frac), flush=True)
print("P-282-c [%s]: %s" % (predictions["P_282_c"]["verdict"], predictions["P_282_c"]["statement"]), flush=True)
print("    hits: %s" % c_hits, flush=True)
print("FALSIFIER fires=%s: %s" % (FALSIFIER_FIRES, predictions["falsifier"]["statement"]), flush=True)
if not FALSIFIER_FIRES:
    print("    improvements found: %s" % improvements, flush=True)

wall = time.time() - T0
print("\nwall time: %.1fs" % wall, flush=True)

out = dict(
    meta=dict(n_cells=len(cells), n_primes=n_primes, n_golden=n_golden, wall_time_s=float(wall),
              coefficients=dict(kappa_A=KAPPA_A, beta_B=BETA_B, gamma_C=GAMMA_C, five_twelfths=FIVE_TWELFTHS),
              form_names=FORM_NAMES, forms_with_A=FORMS_WITH_A),
    window={str(L): win[L] for L in L_LIST},
    table=table,
    predictions=predictions,
)
json.dump(out, open(OUT, "w"), indent=1)
print("saved", OUT, flush=True)
print("saved", JL, flush=True)
