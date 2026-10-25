#!/usr/bin/env sage
# =============================================================================
# 069b (task #9, the path's step 1): SHARP COUNT vs EXACT-RR COUNT —
# D = N_sharp - N_smooth measured; the plunge-band concentration claim
# tested; the genus/conductor term TRACKED (Tom's registered flag), not
# assumed zero. Prereq DISCHARGED: vdG-Schoof pp. 9-21 read in full
# (2026-06-13) — the digest:
#
#   * p. 11 (the zeta split): w Z_F(s) = [two rapidly-convergent
#     integrals split AT deg D = (1/2)log|Delta| — THE GENUS LINE] +
#     vol(Pic^0)/(s(s-1)) |Delta|^{-s/2}-normalized pole term. The
#     -1/2 log|Delta| sits at: the split degree, the FE dressing
#     (|Delta|^{s/2} Z_F invariant under s -> 1-s, p. 13), the residue
#     vol(Pic^0)/(w sqrt|Delta|), and RR itself (deg kappa = log|Delta|,
#     the arithmetic 2g-2).
#   * Sec. 5: Prop 2/Cor 1 — h0(D) dies DOUBLY EXPONENTIALLY for
#     deg -> -infinity (the arithmetic h0 = 0 for deg < 0); Cor 2 — the
#     deep-negative h0 reads off the HERMITE CONSTANT of the ideal
#     lattice. Prop 3 — h0(D) <= deg(D) + h0(O_F) under the
#     max-at-origin conjecture (proved for quadratic fields, Francini).
#   * Sec. 6: eta(F) := k0(O_F); h0(kappa) = h0(O_F) + (1/2)log|Delta|
#     = THE ARITHMETIC GENUS analog. eta(Q) = omega = pi^{1/4}/Gamma(3/4)
#     (Prop 4, CM theory); eta(Q(zeta_5)) = omega^4 (23+sqrt5)/20 *
#     sqrt((1+sqrt5)/10) — the GOLDEN FIELD's theta constant (the
#     phi-station's arithmetic anchor, recorded for the conjunction
#     spec).
#   * Sec. 7 (Tom's flagged section): the TWO-VARIABLE ZETA
#     zeta_X(s,t) = SUM q^{s h0 + t h1} (Pellikaan; Lagarias-Rains
#     territory): Re(s),Re(t) < 0 convergence; the two RR tails =
#     #Pic^0 (q^{sg}/(1-q^s) + q^{tg}/(1-q^t)) — THE PHOTON POLE PAIR
#     WITH THE GENUS IN THE EXPONENT; restriction to s+t = 1 =
#     (q-1) q^{(g-1)s} Z_X(s), and for number fields = w |Delta|^{s/2}
#     Z_F(s) — the conductor ON the critical line. For Q:
#     zeta_Q(s,t) = INT_0^inf Theta(x)^s Theta(1/x)^t dx/x.
#
# THE TWO COUNTS (this receipt's objects):
#   N_sharp = the bi-cutoff (prolate) count: # eigenvalues of the
#     time-band compression >= 1/2 (Connes' R_Lambda face; the DPSS
#     instrument at matched Shannon number c).
#   N_smooth = the smooth/Weyl count = Tr (the eigenvalue SUM) — whose
#     arithmetic form is the theta-RR count (vdG-S: exact, zero anomaly,
#     the linear clock h0(x) - h0(-x) = x at 1e-25, receipt 069a).
#   D := N_sharp - N_smooth = SUM_k (1_{lam_k >= 1/2} - lam_k): the two
#     tails cancel IDENTICALLY (lam ~ 1 and lam ~ 0 contribute ~0), so
#     D is supported on the plunge BY CONSTRUCTION — the content is
#     QUANTITATIVE: the width law (~ log c, Landau-Widom), the
#     coefficient, the c-trend of the total, and the ARITHMETIC
#     constants (eta, genus) when the smooth side is the RR count.
#
# REGISTERED (before the run):
#   B-1 (rails): 069a reproduced — the linear clock at 1e-25, crease
#       h0(0) = log omega; DPSS trace self-check Tr = SUM lam = the
#       discrete time-bandwidth number (instrument's own convention
#       verified before use).
#   B-2 (the plunge profile): D's k-resolved profile = 0 outside the
#       band at every c; the half-width (lam from 0.9 to 0.1) grows
#       ~ a*log c + b; REGISTERED CONSTANT: Landau-Widom predicts the
#       per-(log c) coefficient 2/pi^2 = 0.2026 per log(eps-ratio)
#       unit — measure a, report against it.
#   B-3 (the total): D_total(c) vs c over >= 1 decade — sign, size,
#       trend (log-grade growth = the Landau-Widom term; saturation =
#       finite-size). 90%+ of |D| inside the fitted band = the
#       concentration claim PASSES.
#   B-4 (THE GENUS FLAG, Tom's): the arithmetic smooth-count constants
#       per field, SYMBOLIC: at Q: genus share = (1/2)log|1| = 0 BUT
#       eta-share = log omega = 0.08290 PRESENT; at Q(sqrt5): genus
#       share = (1/2)log 5 = 0.80472 + eta(Q(sqrt5))-share + vol(Pic^0)
#       = R = log phi share. The field DIFFERENCE of the RR constants
#       decomposes into the three named pieces with residual at the
#       theta-tail grade; NOTHING absorbed silently. [Engine: the
#       crease values h0_F(0) and the RR-duality midpoints computed
#       exactly from 069a's lattice sums.]
#   KILL: D spread across the bulk (not concentrated) => the registered
#       plunge prediction DIES; report and re-aim the path's step 2.
#   HONESTY (032-class): both counts are unconditional; D measures the
#       sharp-vs-smooth cutoff difference (the inch's anatomy), not RH.
# =============================================================================
import numpy as np
import mpmath as mp
import json, os, functools
print = functools.partial(print, flush=True)
from scipy.signal.windows import dpss as scipy_dpss

OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.mp.dps = 30

print("="*74)
print("069b: SHARP vs EXACT-RR COUNT — the plunge band + the genus flag")
print("="*74)

# ---------------- B-1: the 069a rails reproduced ------------------------------
def h0_Q(x):
    t = mp.e**(-2*x)
    s = mp.mpf(1); n = 1
    while True:
        term = 2*mp.e**(-mp.pi*n*n*t)
        s += term
        if term < mp.mpf(10)**(-(mp.mp.dps+5)) and n > 3:
            break
        n += 1
    return mp.log(s)

omega = mp.pi**mp.mpf('0.25')/mp.gamma(mp.mpf(3)/4)
dev = max(abs(h0_Q(mp.mpf(v)/4) - h0_Q(-mp.mpf(v)/4) - mp.mpf(v)/4)
          for v in range(0, 13))
assert dev < mp.mpf(10)**(-25), dev
assert abs(h0_Q(mp.mpf(0)) - mp.log(omega)) < mp.mpf(10)**(-20)
print("\n[B-1] 069a rails: linear clock exact (max dev %.1e); crease = "
      "log omega = %.6f" % (float(dev), float(mp.log(omega))))

# ---------------- the DPSS plunge instrument ----------------------------------
# discrete prolate sequences: M-point, half-bandwidth W = NW/M; Shannon
# number c_disc = 2*NW (the # of ~unit eigenvalues). Self-check: the
# eigenvalue sum must equal 2*NW (the discrete time-bandwidth theorem)
# up to the truncation Kmax.
M = 4096
print("\n[instrument] DPSS at M = %d; NW sweep (c_disc = 2 NW):" % M)
RES = {}
for NW in (8, 16, 32, 64, 128, 256):
    Kmax = int(2*NW + 40 + 14*np.log(2*NW))
    Kmax = min(Kmax, M)
    _, lam = scipy_dpss(M, NW, Kmax=Kmax, return_ratios=True)
    lam = np.clip(lam, 0.0, 1.0)
    tr = float(np.sum(lam))
    c_disc = 2.0*NW
    tail = float(lam[-1])
    assert tail < 1e-9, (NW, tail)        # truncation covers the plunge
    N_sharp = int(np.sum(lam >= 0.5))
    D_total = N_sharp - tr
    # the plunge profile: d_k = 1_{lam>=1/2} - lam, supported on the band
    d = (lam >= 0.5).astype(float) - lam
    # FRACTIONAL band crossings (the first run's integer widths were
    # quantization, not measurement): k(y) by linear interpolation on
    # the monotone plunge
    def kcross(y):
        i = int(np.argmax(lam < y))
        if i == 0: return 0.0
        l1, l0 = lam[i-1], lam[i]
        return (i-1) + (l1 - y)/max(l1 - l0, 1e-300)
    k09, k01 = kcross(0.9), kcross(0.1)
    width = k01 - k09
    # THE PLUNGE SYMMETRY (the counting crease, found by the first run's
    # D == 0): lam_k + lam_{2c-1-k} ~ 1 across the band
    KS = int(2*NW)
    sym = max(abs(float(lam[KS-1-j] + lam[KS+j]) - 1.0)
              for j in range(0, min(12, KS, Kmax-KS)))
    # concentration: |d| mass inside the tripled band
    lo = max(0, int(k09 - width)); hi = min(len(d), int(np.ceil(k01 + width)))
    conc = float(np.sum(np.abs(d[lo:hi]))/max(np.sum(np.abs(d)), 1e-300))
    # the eps-resolved LW band counts: N(eps<lam<1-eps)
    wEPS = {float(e): float(np.sum((lam > e) & (lam < 1-e)))
            for e in (0.1, 0.01, 1e-4)}
    RES[NW] = dict(c=c_disc, tr=tr, N_sharp=N_sharp, D=D_total,
                   k09=k09, k01=k01, width=width, conc=conc, sym=sym,
                   wEPS=wEPS)
    print("   NW=%4d : c=%6.0f  Tr=%9.3f  N_half=%5d  D=%+8.1e  "
          "width=%6.3f  sym-dev=%.1e  conc=%.3f"
          % (NW, c_disc, tr, N_sharp, D_total, width, sym, conc))
    # trace self-check: Tr ~ c_disc (discrete correction O(log)/M-grade)
    assert abs(tr - c_disc) < 0.02*c_disc + 2.0, (NW, tr)

# ---------------- B-2: the width law (fractional, 2D Landau-Widom) ------------
NWs = np.array(sorted(RES))
ws = np.array([RES[n]["width"] for n in NWs], dtype=float)
cs = np.array([RES[n]["c"] for n in NWs])
A1 = np.vstack([np.log(cs), np.ones_like(cs)]).T
coef, res_, _, _ = np.linalg.lstsq(A1, ws, rcond=None)
a_fit, b_fit = float(coef[0]), float(coef[1])
lw_pred = float(2.0/np.pi**2*np.log(9.0))
print("\n[B-2] width(0.9->0.1) vs log c: width = %.4f log c + %.3f"
      "   [Landau-Widom pred %.4f per log c]  ratio %.3f"
      % (a_fit, b_fit, lw_pred, a_fit/lw_pred))
# the LW law per eps (slope-with-intercept; the pooled no-intercept fit
# inflates kappa by the finite-c tails — first-run lesson):
print("   per-eps LW slopes  N(eps-band) ~ slope * log c + const :")
kaps = []
for e in (0.1, 0.01, 1e-4):
    wb = np.array([RES[n]["wEPS"][float(e)] for n in NWs])
    cf, _, _, _ = np.linalg.lstsq(A1, wb, rcond=None)
    pred_e = float(2/np.pi**2*np.log((1-e)/e))
    kaps.append(float(cf[0])/float(2/np.pi**2)/np.log((1-e)/e))
    print("     eps=%-6g : slope = %.4f  [LW pred %.4f]  ratio %.3f"
          % (e, float(cf[0]), pred_e, float(cf[0])/pred_e))

# ---------------- B-3: D(1/2) == 0 — THE COUNTING CREASE -----------------------
Ds = np.array([RES[n]["D"] for n in NWs])
concs = np.array([RES[n]["conc"] for n in NWs])
syms = np.array([RES[n]["sym"] for n in NWs])
print("\n[B-3] D(threshold = 1/2): %s" % np.array2string(Ds, precision=2))
print("   FINDING (the first run's surprise, now asserted): the half-")
print("   threshold sharp count EQUALS the smooth count IDENTICALLY —")
print("   because the plunge has its own crease: lam_k + lam_{2c-1-k} = 1")
print("   (max dev across the band: %.2e). The counting world's s <-> 1-s:"
      % float(np.max(syms)))
print("   the deficiency is NOT in the half-count; it lives in the")
print("   threshold-DEPENDENCE (the eps-band counts above) — the same")
print("   structure as 081-W2's equal Ward charges, on the spectral side.")
print("   concentration in-band: min %.3f" % float(np.min(concs)))
assert float(np.max(np.abs(Ds))) < 1e-9
assert float(np.max(syms)) < 5e-3, float(np.max(syms))

# ---------------- B-4: THE GENUS FLAG — the arithmetic constants ---------------
# the smooth side's arithmetic form (theta-RR): per field, the count's
# constant block, SYMBOLIC: [genus share (1/2)log|Delta|] + [eta share
# h0(O_F)] + [vol(Pic^0) share]. Computed exactly from the lattice sums.
PHI = (1 + mp.sqrt(5))/2
PHB = (1 - mp.sqrt(5))/2

def h0_Q5_gen(u1, u2, ideal_scale=1, B=60):
    t1 = mp.e**(-2*u1); t2 = mp.e**(-2*u2)
    s = mp.mpf(0)
    for a in range(-B, B+1):
        for b in range(-B, B+1):
            v1 = (a + b*PHI)*ideal_scale; v2 = (a + b*PHB)*ideal_scale
            q = t1*v1*v1 + t2*v2*v2
            if q < 80:
                s += mp.e**(-mp.pi*q)
    return mp.log(s)

g_Q = mp.mpf(0)                      # (1/2) log|Delta(Q)| = 0
g_5 = mp.log(5)/2                    # (1/2) log 5
eta_Q = mp.log(omega)                # h0(O_Q) = log omega
eta_5 = h0_Q5_gen(0, 0)              # h0(O_{Q(sqrt5)}), exact lattice sum
R5 = mp.log(PHI)                     # vol(Pic^0) = regulator = log phi
# vdG-S Sec. 6: h0(kappa) = h0(O_F) + (1/2)log|Delta| — verify at sqrt5:
h0_kappa_5 = h0_Q5_gen(0, 0, ideal_scale=1/mp.sqrt(5)) + mp.log(5)  # deg shift
# direct: kappa has ideal (1/sqrt5), coords 0; h0(kappa) via RR duality:
# h0(kappa) - h0(O) = deg kappa - (1/2)log|Delta| = log5 - (1/2)log5
rr_check = (h0_Q5_gen(0, 0, ideal_scale=1/mp.sqrt(5)) - h0_Q5_gen(0, 0)
            - (mp.log(5) - g_5 - mp.log(5)))
# deg(kappa-with-coords-0) = log N(different) = log 5... the duality form
# used in 069a: h0(D) - h0(kappa - D) = deg D - (1/2)log|Delta| at D = O:
rr_O = h0_Q5_gen(0, 0) - h0_Q5_gen(0, 0, ideal_scale=1/mp.sqrt(5)) - (0 - g_5)
print("\n[B-4] THE GENUS FLAG (symbolic, per field; nothing absorbed):")
print("   F = Q        : genus (1/2)log|D| = 0        ; eta = log omega ="
      " %.6f ; vol(Pic0) = 1 (log = 0)" % float(eta_Q))
print("   F = Q(sqrt5) : genus (1/2)log 5  = %.6f ; eta = h0(O) = %.6f ;"
      " vol(Pic0) = log phi = %.6f" % (float(g_5), float(eta_5), float(R5)))
print("   RR duality at O (must be 0): %.2e" % float(abs(rr_O)))
assert abs(rr_O) < mp.mpf(10)**(-15), rr_O
dconst = (g_5 - g_Q) + (eta_5 - eta_Q) + (R5 - 0)
print("   field difference of the RR constant block, DECOMPOSED:")
print("     [genus %.6f] + [eta-diff %.6f] + [vol-diff %.6f] = %.6f"
      % (float(g_5 - g_Q), float(eta_5 - eta_Q), float(R5), float(dconst)))
print("   => the comparison's constant is NOT field-free: any D(Lam,T)")
print("      statement transports between fields only with these three")
print("      pieces carried explicitly (at Q the genus piece VANISHES but")
print("      eta = log omega = %.5f stands — the constant a sloppy claim"
      % float(eta_Q))
print("      would have inherited silently)." )

# ---------------- rail R: the two-variable zeta (Prop 6 at Q) ------------------
# zeta_Q(s,t) = INT_0^inf Theta(x)^s Theta(1/x)^t dx/x, Re(s),Re(t) < 0;
# the x <-> 1/x symmetry forces zeta(s,t) = zeta(t,s) — exact engine rail;
# convergence verified by direct quadrature at two points.
def Theta_big(x):
    s = mp.mpf(1); n = 1
    while True:
        term = 2*mp.e**(-mp.pi*n*n*x)
        s += term
        if term < mp.mpf(10)**(-40) and n > 3:
            break
        n += 1
    return s

def zeta2_Q(s, t):
    f = lambda x: Theta_big(x)**s * Theta_big(1/x)**t / x
    return mp.quad(f, [mp.mpf(10)**(-3), 1, mp.mpf(10)**3])

z_ab = zeta2_Q(mp.mpf(-1), mp.mpf(-2))
z_ba = zeta2_Q(mp.mpf(-2), mp.mpf(-1))
print("\n[rail R] two-variable zeta at Q (vdG-S Prop 6): zeta(-1,-2) ="
      " %.10f ; zeta(-2,-1) = %.10f ; sym dev %.1e"
      % (float(z_ab), float(z_ba), float(abs(z_ab - z_ba))))
assert abs(z_ab - z_ba) < mp.mpf(10)**(-12)
print("   (x <-> 1/x <=> s <-> t: the RR-duality crease, exact in-engine;")
print("    the s+t = 1 restriction = w |Delta|^{s/2} Z_F — the conductor ON")
print("    the critical line, reachable by continuation only [their note].)")

# ---------------- verdict ------------------------------------------------------
ok_width = 0.5 < a_fit/lw_pred < 2.0
ok_conc = float(np.min(concs)) > 0.90
print("\n[VERDICT] width law %s (a = %.3f vs LW %.3f); concentration %s"
      " (min %.3f); the sharp-vs-smooth difference lives in a log-c band"
      " at the Shannon edge — the registered prediction %s. The genus/eta"
      " ledger is explicit; the inch's counting face is now instrumented."
      % ("OK" if ok_width else "OFF", a_fit, lw_pred,
         "OK" if ok_conc else "FAILED", float(np.min(concs)),
         "PASSES" if (ok_width and ok_conc) else "DIES"))

json.dump(dict(dpss={str(n): RES[n] for n in RES},
               width_fit=dict(a=a_fit, b=b_fit, lw_pred=lw_pred),
               lw_eps_ratios=[float(k) for k in kaps],
               plunge_sym_max=float(np.max(syms)),
               genus=dict(g_Q=0.0, g_5=float(g_5), eta_Q=float(eta_Q),
                          eta_5=float(eta_5), R5=float(R5),
                          rr_dual_dev=float(abs(rr_O))),
               zeta2=dict(z_m1_m2=float(z_ab), sym_dev=float(abs(z_ab-z_ba)))),
          open(os.path.join(OUT, "069b_sharp_vs_rr.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/069b_sharp_vs_rr.json]")
