# compute/sage/w_in_strip.sage -- driver for the w_in_strip experiment (run 2026-10-26; Tom: "w in the strip should be obvious is the connextion holds"; LIVE_PROOF section 0.4 items 8, 9 / hints register H79, H80, H81, H82).
# Usage (from the repository root, Sage on PATH):   [W_OUT=<folder>] [W_SAVE_NODES=1] sage compute/sage/w_in_strip.sage p [TTOP]      (p = 5003 or 20021, the levels of the run; TTOP = top of the t range of the nodes, default 40.6)
# This file is the CHEAP CLOSED-FORM PART of the experiment and nothing else: (1) the rows of the eta row (S, D, a) are integer-valued and the window identities hold; (2) the closed forms of the iota-parity parts of the edge theta for u >= 1,
#     g_+(u) = theta_{S+ - 3a}(u) - 3 sqrt(p/108) u^-1 theta_a(u p/108),   g_-(u) = theta_{S- - 3a}(u) + 3 sqrt(p/108) u^-1 theta_a(u p/108),   S+- = (S +- D)/2,   theta_c(u) = sum c(n) e^{-lam n u}, lam = 2 pi/sqrt(p),
#     agree, at real u, with (g +- iota g)/2 where g = theta_S - 6 theta_a (direct sum) and iota g(u) = u^-2 g(1/u) (direct sum at 1/u, no use of the fricke relation): this IS the fricke relation theta_S(1/y) = y^2 theta_D(y) read on the rows;
#     (3) E+-(s) = int_1^oo g+-(u)(u^{s-1} +- u^{1-s}) du = (E(s) +- E(2-s))/2, computed from node values of g+- on rotated rays in ball arithmetic (Sage CBF, 256 bits, recomputed at 384 bits) and float64 Gauss-Legendre quadrature,
#     agrees with the mpmath incomplete-Gamma closed form of E+- and with the Lean three-piece form of E at s and at 2 - s (wis_common.mp_refs); (4) the line test E+(1+it) = Re E(1+it), E-(1+it) = i Im E(1+it) at 0.1 <= t < 40 against the
#     receipt's float EdgeMellin (compute/sage/front_law/fl_common.E_line, an independent code path); (5) the band edges of the node quadrature are continuous. A rule for these five items only (never set by hand) ends the file.
#     Everything else (the zeros of E+- in the box, the shell forms off the line, the Polya check, the cancellation at the zeros of Lambda_S, the controls, the two-term model) is the agent's scripts in compute/sage/w_in_strip/ (README.md there:
#     run order, inputs); with W_SAVE_NODES=1 this driver also writes nodes_eta_<p>.npz and nodes_eta_<p>_p384.npz (the format of wis_nodes.sage) into the output folder, which wis_zeros.py, wis_check.py, wis_shell.py read: leave them out of git.
#   edits to wis_nodes.sage (its body is the function compute_nodes below; no other change): (1) the inputs come from arrays in memory (S, D, a as int64 from fl_common.load; p, N, n0, tw = 6) instead of the npz file inp_eta_<p>.npz that wis_prep.py writes,
#       and the output dict is returned instead of np.savez'd; (2) PREC and TTOP are arguments (TTOP replaces the environment variable WIS_TTOP); (3) the progress print of each band is kept without the file name. (4) the rest of this file
#       (rows, closed forms, comparison with mpmath, line test, rule, output folder with no-overwrite and tee) is new. sha256 of the agent's wis_nodes.sage: see the receipt's RUN.md.
# STATUS: the experiment was run by an agent in a scratch folder, script by script (2026-10-26, scratch files 13:03 to 13:29 EDT, about 30 min of wall time on at most 3 processes at load 5 to 8). This driver was assembled when the run was
#     PACKAGED and re-executed then at p = 5003 and 20021 (see the receipt's RUN.md for what it reproduced). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by this file; the receipt's VERDICT
#     (negative) is for the PRE-REGISTERED P1 (all zeros of E+ and E- in the box on Re s = 1), which fails at 5003 and is not decided by this file: this file's rule is for the closed forms and the line test only. Sage may write w_in_strip.sage.py
#     beside this file: delete it.
#
# ---- PROPOSAL (written before any computation, 2026-10-26: proposal.md written 13:04:45; the first computation, wis_prep.py, ran 13:05:27; the full text is receipts/2026-10-26_w_in_strip/proposal.md) ----
QUESTION   = ("Tom, 2026-10-26: 'w in the strip should be obvious is the connextion holds'. The Fricke involution W acts on the eta row's edge theta g = theta_S - 6 theta_a as iota: g(u) -> u^-2 g(1/u), s <-> 2 - s on the Mellin side. Split the "
              "level error E(s) = Lambda_S(s) - 6 Gamma(s) (sqrt p/2 pi)^s L(eta, s) into E+-(s) = (E(s) +- E(2-s))/2. Do E+ and E- have every zero in 0 < Re s < 2 on Re s = 1 (0 < Im s <= 40) at p = 5003 and 20021, while Lambda_S has its off-line "
              "zeros (5003: 0.534 + 7.201i, 0.557 + 8.648i, 0.560 + 9.825i, 0.470 + 10.725i)? Which pieces cancel at those zeros?")
HYPOTHESIS = ("Orchestrator's prediction, written before the run: if the shell picture holds, E+(s) = 2C K_{s-1}(2X) + 2(c14 + c41) cosh((s-1) log 2) K_{s-1}(4X) + ... and E-(s) = 2(c14 - c41) sinh((s-1) log 2) K_{s-1}(4X) + ..., X = 2 pi sqrt(p)/108; "
              "sinh vanishes only at s - 1 = i pi k/log 2 and K_nu(x), x > 0, vanishes only at purely imaginary nu (Polya 1926; de Bruijn 1950), so EVERY zero of E+ and of E- in 0 < Re s < 2 lies on Re s = 1, while Lambda_S has off-line zeros; the "
              "off-line zeros of the level then come only from the sum 6 Phi_target + E+ + E-. Agent's priors (proposal.md): Polya covers ONE shell and the product sinh K, not a sum of K's with different arguments; E+- line-zeroed below the turning "
              "points (2X for E+, 4X for E-) with 0.9, above them 0.5; the random-vector controls of sector_split (no window, no target) can only say whether line-zeroing of W-parity parts is generic.")
REFUTES    = ("Agent (proposal.md): P1 all zeros of E+ and E- in 0 < Re s < 2, 0 < Im s <= 40 lie on Re s = 1 to 1e-6, at 5003 and 20021 (PASS if every zero has |Re s - 1| <= 1e-6; FAIL if any has |Re s - 1| > 1e-3, confirmed by the argument "
              "principle on a small rectangle). P2 E- = 2 Delta sinh((s-1) log 2) K_{s-1}(4X) off the line, sigma in {0.5, 0.75, 1.25, 1.5}, t < 4X, to 1e-2. P3 E+ = 2C K_{s-1}(2X), t < 2X, to 1e-3. P4 K_nu(x), x = 2X, 4X, has no zeros "
              "with Re nu != 0 in |nu| <= 40 (argument principle). P5 at each off-line zero of Lambda_S at 5003 none of Phi, E+, E- vanishes (each > 1e-3 of the largest), Phi + E+ + E- = 0. Line test E+(1+it) = Re E, E-(1+it) = i Im E to 1e-8. "
              "Control: the three random photon-free vectors at 5003, same grid. Verdict: positive if P1 passes at both levels, negative if P1 fails at either. This driver (closed forms and line test only): any item of the rule below failing at p.")
NODES      = ["RH_CMStrip_F_sub_L_eq", "RH_Mellin_inv_eq", "RH_Mellin_im_eq_zero_of_inv_fixed"]   # proposal.md names the sealed F_sub_L_eq, StripLevel.fricke and the two Gate-A stubs; no Lean is written or run
# ---- PARAMETERS AND PRECISION (this part) ----
# rows: integers (int64) read through compute/sage/front_law/fl_common.load from new-physics brandt_rows/rows_<p>.npz (read in place, never copied). Nodes: ball arithmetic (CBF/RBF) at 256 bits, recomputed at 384 bits; rounded to complex128; E+- by float64
# Gauss-Legendre panels on rays u = e^{v + i alpha}. References: mpmath (dps 50 for the real-u identities; wis_common.mp_refs for the incomplete-Gamma closed forms), the receipt's float EdgeMellin for the line test. Sage's ball radii at large
# rotation angles are not rigorous bounds here (they blow up); correctness rests on the 256/384-bit agreement and the mpmath references, as in RESULTS.md.
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, math, datetime, platform
sys.dont_write_bytecode = True
sys.stdout.reconfigure(line_buffering=True)
import numpy as np, mpmath as mp
p = int(sys.argv[1]); TTOP = float(sys.argv[2]) if len(sys.argv) > 2 else 40.6
assert p in (5003, 20021), "the levels of the run are 5003 and 20021 (rows with a Fricke dual cached in new-physics)"
NAME = "w_in_strip"
DATE = datetime.date.today().isoformat()
REPO = os.getcwd()
assert os.path.exists(os.path.join(REPO, "compute", "sage", "front_law", "fl_common.py")), "run from the repository root"
sys.path.insert(0, os.path.join(REPO, "compute", "sage", "front_law")); sys.path.insert(0, os.path.join(REPO, "compute", "sage", "w_in_strip"))
import fl_common as F, wis_common as W
OUT = os.path.abspath(os.environ.get("W_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "wis_rule_%d.json" % p)):
    raise SystemExit("wis_rule_%d.json already exists in %s: a rerun is a new dated folder (set W_OUT); stop, do not overwrite" % (p, OUT))
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "wis_driver_%d.log" % p), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
IM = complex(0.0, 1.0); SIX = np.int64(6)
# ---- (1) the rows ----
d = F.load(p)
Sv = np.round(d["S"]).astype(np.int64); Dv = np.round(d["D"]).astype(np.int64); av = np.round(d["aeta"]).astype(np.int64)
integer_valued = bool(np.all(Sv == d["S"]) and np.all(Dv == d["D"]) and np.all(av == d["aeta"]))
N = int(p // 108); n0 = int(d["n0"]); NMAX = len(Sv) - 1
window = bool(np.all(Dv[1:N + 1] == 0) and np.all(Sv[1:N + 1] == SIX * av[1:N + 1]) and n0 == N + 1 and Dv[n0] != 0)
log("rows: p = %d, N = p/108 = %d, n0 = %d, NMAX = %d, a has %d entries; integer-valued %s; window (D = 0, S = 6a on 1..N, D(N+1) != 0): %s" % (p, N, n0, NMAX, len(av), integer_valued, window))
# ---- (2) the closed forms of g+-(u) at real u >= 1 against (g +- iota g)/2, mpmath ----
mp.mp.dps = int(60)
lam_m = 2 * mp.pi / mp.sqrt(p); Nr_m = mp.mpf(p) / 108; mu_m = lam_m * Nr_m; rN_m = mp.sqrt(Nr_m); CUT = 150
def tsum(c, scale, w):
    """sum_{n >= 1} c[n] e^{-scale n w} (c integer array), stopped when scale n w > CUT; raises if the array is too short."""
    tot = mp.mpf(0); n = 1; L = len(c)
    while n < L:
        x = scale * n * w
        if x > CUT: return tot
        if c[n] != 0: tot += int(c[n]) * mp.exp(-x)
        n += 1
    raise RuntimeError("array too short for the cut-off at w = %s" % w)
cp_arr = (Sv + Dv - SIX * av); cm_arr = (Sv - Dv - SIX * av)       # 2 (S+ - 3a), 2 (S- - 3a)
cdir = (Sv - SIX * av)
real_u = [1.1, 1.25, 1.5, 2.0]; cf = []     # not u = 1, where g- = 0 by parity
for u in real_u:
    um = mp.mpf(float(u))
    thp = tsum(cp_arr, lam_m, um) / 2; thm = tsum(cm_arr, lam_m, um) / 2
    Ta = 3 * rN_m / um * tsum(av, mu_m, um)                       # 3 sqrt(Nr) u^-1 theta_a(Nr u)
    gp = thp - Ta; gm = thm + Ta
    g = tsum(cdir, lam_m, um)                                      # g(u) = sum (S - 6a)(n) e^{-lam n u}, the window cancels
    y = 1 / um
    ig = (tsum(Sv, lam_m, y) - 6 * tsum(av, lam_m, y)) / um ** 2   # iota g(u) = u^-2 g(1/u), g(1/u) = theta_S(1/u) - 6 theta_a(1/u) by the direct sums (n up to NMAX), no fricke relation used
    e_sum = abs(gp + gm - g) / abs(g)
    e_p = abs(gp - (g + ig) / 2) / abs(gp); e_m = abs(gm - (g - ig) / 2) / abs(gm)
    cf.append(dict(u=float(u), gp=float(gp), gm=float(gm), g=float(g), iota_g=float(ig), rel_sum=float(e_sum), rel_plus=float(e_p), rel_minus=float(e_m)))
    log("closed forms at u = %.2f: g+ = %.6e, g- = %.6e; |g+ + g- - g|/|g| = %.1e; |g+ - (g + iota g)/2|/|g+| = %.1e; |g- - (g - iota g)/2|/|g-| = %.1e" % (u, gp, gm, e_sum, e_p, e_m))
# ---- (3) the node values of g+-(u) on rotated rays: the agent's wis_nodes.sage as a function ----
def compute_nodes(S, D, a, p, N, n0, tw, PREC, TTOP):
    isint = S.dtype.kind == 'i'
    CB = ComplexBallField(PREC); RB = RealBallField(PREC)
    lam_f = 2 * math.pi / math.sqrt(p); Nr_f = p / 108.0; X = lam_f * Nr_f
    lam = 2 * RB.pi() / RB(p).sqrt(); Nr = RB(p) / 108; mu = lam * Nr
    half = QQ(1) / 2
    def coerce(v):
        return [ZZ(int(x)) for x in v] if isint else [QQ(float(x)) for x in v]
    cp = coerce(S + D); cm = coerce(S - D); ca = coerce(a)
    twq = QQ(int(round(tw)))
    assert twq == tw
    NMAX = len(S) - 1
    Pc = [cp[n] - twq * ca[n] for n in range(NMAX + 1)]; Mc = [cm[n] - twq * ca[n] for n in range(NMAX + 1)]
    Pc[0] = 0; Mc[0] = 0
    ca[0] = 0
    R = PolynomialRing(CB, 'z')
    cmax = max(max(abs(float(x)) for x in Pc), max(abs(float(x)) for x in Mc), 1.0)
    levels = sorted(set([min(NMAX, int(math.ceil(max(n0, 8) * 1.12 ** k))) for k in range(0, 200)]))
    levels = [L for L in levels if L <= NMAX]
    if levels[-1] != NMAX: levels.append(NMAX)
    PP = {L: R(Pc[:L + 1]) for L in levels}; MM = {L: R(Mc[:L + 1]) for L in levels}
    AM = len(a) - 1
    alevels = sorted(set([min(AM, int(math.ceil(8 * 1.12 ** k))) for k in range(0, 200)]))
    QQp = {L: R(ca[:L + 1]) for L in alevels}
    def pick(levs, need):
        for L in levs:
            if L >= need: return L
        raise RuntimeError("need degree %d > available %d" % (need, levs[-1]))
    TARG = 4 * X + 60 + math.log(cmax * 1e3)
    def gpm_big(u):
        ur = float(u.real().mid())
        need = int(math.ceil(Nr_f + TARG / (lam_f * ur))) + 1
        L = pick(levels, min(need, NMAX)) if need <= NMAX else None
        if L is None: raise RuntimeError("theta needs n up to %d > NMAX %d (Re u = %.4g)" % (need, NMAX, ur))
        z = (-lam * u).exp()
        gp = PP[L](z) * half; gm = MM[L](z) * half
        if tw != 0:
            needa = int(math.ceil(1 + TARG / (lam_f * Nr_f * ur))) + 1
            La = pick(alevels, needa)
            w = (-mu * u).exp()
            T = (twq * half) * Nr.sqrt() / u * QQp[La](w)
            gp = gp - T; gm = gm + T
        return gp, gm
    def gpm(u):
        if float(u.abs().mid()) >= 1.0:
            return gpm_big(u)
        ui = 1 / u
        gp, gm = gpm_big(ui)
        f = ui * ui
        return f * gp, -f * gm
    def gl_panels(u0, u1, h, npt=20):
        x, w = np.polynomial.legendre.leggauss(npt)
        m = max(1, int(math.ceil((u1 - u0) / h)))
        e = np.linspace(u0, u1, m + 1); A = e[:-1, None]; B = e[1:, None]
        return (0.5 * (B - A) * x + 0.5 * (A + B)).ravel(), (0.5 * (B - A) * w).ravel()
    BANDS = [(0.0, 4.0), (4.0, 8.0), (8.0, 12.0), (12.0, 16.0), (16.0, 20.0), (20.0, 24.0), (24.0, 28.0), (28.0, 32.0), (32.0, 36.0), (36.0, 40.6)]
    if TTOP > 40.6:
        BANDS = BANDS[:-1] + [(36.0, 40.0)] + [(40.0 + 4 * k, min(44.0 + 4 * k, TTOP)) for k in range(int(math.ceil((TTOP - 40.0) / 4)))]
    def band_alpha(lo, hi):
        tm = 0.5 * (lo + hi)
        a1 = math.asin(min(1.0, tm / (2 * X)))
        a2 = math.pi / 2 - min(math.pi / 2, 8.0 / hi)
        return max(0.0, min(a1, a2))
    out = {}
    tt0 = time.time()
    nb = n0 if n0 > 0 else 1
    for k, (lo, hi) in enumerate(BANDS):
        al = band_alpha(lo, hi); cal = math.cos(al)
        THR = 110.0
        rhi = 1.0
        while lam_f * nb * rhi * cal - 3.0 * math.log(rhi) < THR: rhi *= 1.1
        rlo = 1.0
        while lam_f * max(N, 1) * cal / rlo - 3.0 * math.log(1 / rlo) < THR: rlo /= 1.1
        omega = hi + 40.0 * math.tan(al) + 40
        h = min(0.05, 6.0 / omega)
        v, w = gl_panels(math.log(rlo), math.log(rhi), h, 20)
        GP = np.zeros(len(v), complex); GM = np.zeros(len(v), complex); rr = 0.0
        RP = np.zeros(len(v)); RM = np.zeros(len(v))
        alb = RB(al)
        for i in range(len(v)):
            u = CB(RB(v[i]).exp() * alb.cos(), RB(v[i]).exp() * alb.sin())
            gp, gm = gpm(u)
            RP[i] = float(gp.abs().rad()); RM[i] = float(gm.abs().rad())
            for G, val in ((GP, gp), (GM, gm)):
                G[i] = complex(float(val.real().mid()), float(val.imag().mid()))
                m = float(val.abs().mid())
                if m > 0: rr = max(rr, float(val.abs().rad()) / m)
        out["b%d_v" % k] = v; out["b%d_w" % k] = w; out["b%d_alpha" % k] = al
        out["b%d_gp" % k] = w * GP; out["b%d_gm" % k] = w * GM; out["b%d_relrad" % k] = rr
        out["b%d_radp" % k] = w * RP; out["b%d_radm" % k] = w * RM
        log("[%d bit %6.1fs] band %d [%g,%g) alpha=%.4f nodes=%d v in [%.2f,%.2f] max rel radius %.2e" % (PREC, time.time() - tt0, k, lo, hi, al, len(v), v[0], v[-1], rr))
    out["bands"] = np.array(BANDS); out["p"] = p; out["X"] = X; out["N"] = N; out["n0"] = n0; out["tw"] = tw
    return out
class EpmD(W.Epm):
    """wis_common.Epm built from the in-memory node dict (its __init__ reads an npz file)."""
    def __init__(self, Z):
        self.p = int(Z["p"]); self.X = float(Z["X"]); self.bands = [tuple(b) for b in Z["bands"]]
        self.B = []
        for k in range(len(self.bands)):
            self.B.append(dict(v=Z["b%d_v" % k], a=float(Z["b%d_alpha" % k]), gp=Z["b%d_gp" % k], gm=Z["b%d_gm" % k]))
n256 = compute_nodes(Sv.copy(), Dv.copy(), av.copy(), p, N, n0, 6.0, 256, TTOP)
n384 = compute_nodes(Sv.copy(), Dv.copy(), av.copy(), p, N, n0, 6.0, 384, TTOP)
nb = len(n256["bands"]); dmax = 0.0
for k in range(nb):
    for key in ("gp", "gm"):
        A_ = n256["b%d_%s" % (k, key)]; B_ = n384["b%d_%s" % (k, key)]
        dmax = max(dmax, float(np.max(np.abs(A_ - B_)) / np.max(np.abs(B_))))
log("256-bit against 384-bit node values: max over %d bands and g+-, max |diff| / max |w g| = %.2e" % (nb, dmax))
if os.environ.get("W_SAVE_NODES"):
    np.savez(os.path.join(OUT, "nodes_eta_%d.npz" % p), **n256); np.savez(os.path.join(OUT, "nodes_eta_%d_p384.npz" % p), **n384)
    log("W_SAVE_NODES set: nodes written to", OUT, "(leave them out of git)")
Q = EpmD(n256)
cont = []
for k in range(nb - 1):
    t_ = Q.bands[k][1]
    for sg in (0.2, 1.0, 1.8):
        a_ = Q.at([complex(sg, t_)], k=k); b_ = Q.at([complex(sg, t_)], k=k + 1)
        cont.append((float(abs(a_[0][0] - b_[0][0]) / abs(b_[0][0])), float(abs(a_[1][0] - b_[1][0]) / abs(b_[1][0]))))
cont_max = max(max(c[0], c[1]) for c in cont)
log("band-edge continuity of the quadrature (both neighbouring rays at the shared t, sigma 0.2, 1, 1.8): max rel diff %.2e" % cont_max)
# ---- comparison with mpmath at points in the strip ----
pts = [complex(1.0, 2.0), complex(0.5, 3.0), complex(1.5, 10.0), complex(0.3, 15.0), complex(1.0, 22.0)]
mprows = []
for s in pts:
    Es, E2, Ep, Em, Ep2, Em2 = W.mp_refs(d, s)
    P_, M_ = Q.at([s])
    r = dict(s=[s.real, s.imag], absEplus=float(abs(Ep)), absEminus=float(abs(Em)),
             rel_plus_nodes_vs_closed=float(abs(P_[0] - Ep) / abs(Ep)), rel_minus_nodes_vs_closed=float(abs(M_[0] - Em) / abs(Em)),
             rel_plus_closed_vs_lean=float(abs(Ep - Ep2) / abs(Ep)), rel_minus_closed_vs_lean=float(abs(Em - Em2) / abs(Em)),
             rel_E_nodes_vs_lean=float(abs(P_[0] + M_[0] - Es) / abs(Es)))
    mprows.append(r)
    log("s = %s: |E+| = %.3e |E-| = %.3e | nodes vs mpmath closed form: + %.1e - %.1e | closed form vs Lean three-piece at s and 2-s: + %.1e - %.1e | E = E+ + E- nodes vs Lean %.1e"
        % (s, r["absEplus"], r["absEminus"], r["rel_plus_nodes_vs_closed"], r["rel_minus_nodes_vs_closed"], r["rel_plus_closed_vs_lean"], r["rel_minus_closed_vs_lean"], r["rel_E_nodes_vs_lean"]))
# ---- (4) the line test ----
tt = np.arange(float(0.1), float(40.0), float(0.1)); E = F.E_line(d, tt)
P_, M_ = Q.at(np.complex128(1.0) + IM * tt)
lt = dict(n_points=int(len(tt)), max_rel_Eplus_minus_ReE=float(np.max(np.abs(P_ - E.real) / np.abs(E))), max_rel_Eminus_minus_iImE=float(np.max(np.abs(M_ - IM * E.imag) / np.abs(E))),
          max_ImEplus_over_absEplus=float(np.max(np.abs(P_.imag) / np.abs(P_))), max_ReEminus_over_absEminus=float(np.max(np.abs(M_.real) / np.abs(M_))))
log("line test, %d points 0.1 <= t < 40: |E+ - Re E|/|E| max %.1e; |E- - i Im E|/|E| max %.1e; |Im E+|/|E+| max %.1e; |Re E-|/|E-| max %.1e"
    % (lt["n_points"], lt["max_rel_Eplus_minus_ReE"], lt["max_rel_Eminus_minus_iImE"], lt["max_ImEplus_over_absEplus"], lt["max_ReEminus_over_absEminus"]))
# ---- rule for THIS part only, evaluated from the data above; never set by hand ----
# Holds iff: (1) the rows are integer-valued, the window identities hold (D = 0 and S = 6a on 1..N = p/108, D(N+1) != 0); (2) at u in {1.1, 1.25, 1.5, 2}: g+ + g- = g to 1e-30 relative and g+- = (g +- iota g)/2 to 1e-25 relative
# (mpmath dps 60, iota g from the direct sums at 1/u); (3) the 256-bit and 384-bit node values agree to 1e-15 of the largest weighted value; (4) E+-(s) from the nodes equals the mpmath incomplete-Gamma closed form, E+ + E- equals the Lean
# three-piece form E(s), and the closed form equals (E(s) +- E(2-s))/2 of the Lean three-piece form at s and at 2 - s, all to 1e-8 relative (the pre-registered pass line), at the five points; (5) the line test: E+ = Re E and E- = i Im E to
# 1e-8 of |E| on 0.1 <= t < 40; (6) the quadrature is continuous across band edges to 1e-10 relative.
okr = {}
okr["(1) rows integer-valued; window D = 0, S = 6a on 1..N = %d, D(N+1) != 0" % N] = bool(integer_valued and window)
okr["(2) closed forms of g+- at real u = 1.1, 1.25, 1.5, 2: g+ + g- = g (1e-30), g+- = (g +- iota g)/2 (1e-25), direct sums at 1/u"] = bool(all(c["rel_sum"] < 1e-30 and c["rel_plus"] < 1e-25 and c["rel_minus"] < 1e-25 for c in cf))
okr["(3) node values at 256 and 384 bits agree to 1e-15"] = bool(dmax < 1e-15)
okr["(4) E+- from the nodes = mpmath closed form = (E(s) +- E(2-s))/2 of the Lean three-piece form, and E+ + E- = E(s), to 1e-8 at 5 points"] = bool(all(max(r["rel_plus_nodes_vs_closed"], r["rel_minus_nodes_vs_closed"], r["rel_plus_closed_vs_lean"], r["rel_minus_closed_vs_lean"], r["rel_E_nodes_vs_lean"]) < 1e-8 for r in mprows))
okr["(5) line test: E+(1+it) = Re E(1+it), E-(1+it) = i Im E(1+it) to 1e-8 of |E|, 0.1 <= t < 40"] = bool(lt["max_rel_Eplus_minus_ReE"] < 1e-8 and lt["max_rel_Eminus_minus_iImE"] < 1e-8)
okr["(6) band-edge continuity of the quadrature to 1e-10"] = bool(cont_max < 1e-10)
for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
ident = all(okr.values())
json.dump(dict(p=int(p), TTOP=float(TTOP), N=int(N), n0=int(n0), NMAX=int(NMAX), rule=okr, identities_hold=bool(ident), closed_forms_real_u=cf, nodes_256_vs_384_max=float(dmax), band_edge_continuity_max=float(cont_max), mp_points=mprows, line_test=lt,
               sage=version(), python=platform.python_version(), numpy=np.__version__, mpmath=mp.__version__, seconds=time.time() - t0),
          open(os.path.join(OUT, "wis_rule_%d.json" % p), "w"), indent=1, default=float)
print("IDENTITIES (closed-form part) at p = %d: %s ; registered P1 (every zero of E+ and E- in the box on Re s = 1): not decided here (agent's wis_zeros.py; the receipt's RESULTS.md)" % (
    p, "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_)))
