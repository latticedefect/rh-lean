# compute/sage/sector_split.sage -- driver for the sector-split experiment (run 2026-10-26; hints register H14 / H10 / H6 / H31 / H7 / H42 / H35 / H2).
# Usage (from the repository root, Sage on PATH):   sage compute/sage/sector_split.sage p NCPU NMAX [QV]
#     the packaged run:   sage compute/sage/sector_split.sage 167 NCPU 16000 61     and     sage compute/sage/sector_split.sage 1013 NCPU 16000 31
#     (NCPU is not in the logs; the theta series of the class pairs, 36 at 167 and 66 at 1013, run under @parallel(ncpus=NCPU)).
# This file is the EXACT-IDENTITY CHECK of the experiment (the agent's ss_exact.sage) and nothing else. Parts (A)-(D) are the Python / mpmath scripts in
# compute/sage/sector_split/ (README.md there: run order and inputs). The body below is ss_exact.sage with FOUR changes and no other:
#   (1) the level data is read from the hecke_generator receipt, compute/receipts/2026-10-26_hecke_generator/level_<p>.json (the agent read the byte-identical
#       scratch copy ../exp_hecke_generator/level_<p>.json; cmp at packaging), instead of a sibling scratch folder;
#   (2) every output (ss_exact_<p>.json, ss_exact_<p>.log, rows_<p>.npz) goes to the output folder OUT = compute/receipts/<today>_sector_split, or the folder in
#       the environment variable SS_OUT, instead of the working directory; it REFUSES to overwrite an ss_exact_<p>.json already there (a rerun is a new dated folder);
#   (3) stdout is also written to OUT/ss_exact_<p>.log (the agent redirected stdout to that file);
#   (4) the last block (verdict rule for THIS part only) is new.
# sha256 of the agent's ss_exact.sage: 43b8639afbd2d69aeea815e76e1c7355f151191247954e9142c6565f9c8ab5ef.
# STATUS: the experiment was run once, by an Opus agent in a scratch folder, script by script (2026-10-26 08:36 to 09:14 EDT). This driver was assembled when it was
# PACKAGED, and the exact-identity part (this file) was then RE-EXECUTED at packaging from the repository root, with SS_OUT pointing at a scratch folder, at both levels:
#     sage sector_split.sage 167 4 16000 61 (15 s)     and     sage sector_split.sage 1013 4 16000 31 (28 s)
# Result: ss_exact_<p>.json equal to the agent's except the "seconds" field, ss_exact_<p>.log equal except timings and the added last line, and rows_<p>.npz
# BYTE-IDENTICAL (sha256 in the receipt's RUN.md). Parts (A)-(D) (compute/sage/sector_split/*.py) were NOT rerun: they are the agent's scripts as run. The receipt's
# RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by this file. The .npz rows are gitignored (compute/receipts/**/*.npz);
# Sage may write sector_split.sage.py beside this file: delete it.
#
# ---- PROPOSAL (written before any run, 2026-10-26 08:36 EDT; the full text is receipts/2026-10-26_sector_split/proposal.md) ----
QUESTION   = ("Split the eta row of the Brandt level p (p = 2 mod 3, CM disc -108, window N = p/108) by the Fricke involution W = B(p) into its two root-number sectors "
              "S+-(n) = <x+-, B(n) x+->, x+- = (1 +- W)x_eta/2 (so S = S+ + S-, D = S+ - S-), and ask for each sector: where are its zeros "
              "(do the 'colour-balanced' halves each carry L(eta)'s zeros at 1/2 + i gamma_eta, hints H14 / H10 / H6), do the two sectors interlace on the level's line "
              "(Hermite-Biehler, H2), what does the squeezed Moebius-inverse signal of each sector do (H31 / H7), is 'a positive combination with one root number is "
              "Davenport-Heilbronn above the front' (H42, LIVE_PROOF 0.4 item 3) true of the sectors, and which of this is specific to the CM row "
              "(random photon-free controls)? Levels 167, 1013 (exact + theta rows built here), 5003, 20021, 50021 (rows read from new-physics).")
HYPOTHESIS = ("Part 0, the identity (the orchestrator's derivation, to be checked): S(n) = sum_f w_f lambda_f(n), w_f >= 0, Eisenstein weight 0, sum w_f = 6; "
              "D(n) = sum_f w_f a_f^W lambda_f(n); the sectors' completed functions satisfy Lambda+-(2 - s) = eps+- Lambda+-(s) exactly; S+ = S- = 3a_eta for n < N+1, "
              "equal mass 3 / 3. The orchestrator wrote eps_f = -a_f^W; the pre-run prior (proposal.md) was a_f^W = +eps_f, so Lambda_S(s) = +Lambda_D(2 - s) with D as "
              "Sage stores it and the Lean '-' is D_Lean = -D. On Re s = 1: Lambda+ = Re Lambda_S and Lambda- = i Im Lambda_S. "
              "(A) each sector has the conductor-p zero count, all zeros on Re s = 1, pinned to the phase of 6 Gamma(1+it)(sqrt p/2pi)^(1+it) L(eta, 1+it) (zeros of its real / "
              "imaginary part), not to L(eta)'s zeros 1/2 + i gamma_eta; the eps = -1 sector carries the forced central zero. "
              "(B) the sectors interlace on Re s = 1 at 5003, 20021, 50021 (reproducing forward_zeros T5); open at 1013; fails iff a zero of Lambda_S lies right of Re s = 1; "
              "no failure at the collided pairs (they belong to Xi_p). "
              "(C) both sectors' squeezed signals equal the row's and 1/L(eta)'s inside the window and climb at one rate (0.26 -> 0.47). "
              "(D) the trivial row P_0 is W-fixed: one sector, Lambda- = 0, all zeros on the line; a random photon-free vector has sector zeros on Re s = 1 too, "
              "but its Lambda_S has zeros on both sides of Re s = 1 and interlacing fails (no pinning, no HB).")
REFUTES    = ("Under the hints read literally ('each colour has L(eta)'s low zeros', zeros moving to 1/2): sector zeros near 1/2 + i gamma_eta, refuted if the sectors' zeros are on "
              "Re s = 1 at conductor-p density; the derivation itself is refuted by a sector zero off Re s = 1 inside 0 < Re s < 2 or a count off the conductor-p count by "
              "more than the S(T) scale. (B): 'failure exactly at the collided pairs' is refuted if interlacing holds there. (C): 'same rate' is refuted if the sector exponents "
              "differ by more than the T-median scatter (+-0.03) at N >= 46. (D): 'HB is produced by the window' is refuted if random photon-free controls interlace too. "
              "Part 0: a Q-irreducible Hecke factor on which W is not +-1 (assert), W not self-adjoint, W^2 != 1, W B(q) != B(q) W, or W-eigenvalue and Sage's Atkin-Lehner / T_p "
              "eigenvalue not matching in either sign convention.")
NODES      = []   # none: no node of dag/nodes.yaml bears on this (the sector chain of unit 5 is not registered; hints register C3 / C5 are the nearest)
# Pre-stated reading (proposal.md section 4): the 'hint survives in the other reading' -- the balance S+ = S- on the window is what makes Lambda_S = Lambda+ + Lambda-
# have L(eta)'s zeros; it is refuted if Lambda_S's pinning held without it (control D). Interlacing <=> the phase of Lambda_S(1+it) is monotone <= Lambda_S zero-free on Re s >= 1.
#
# ---- PARAMETERS AND PRECISION (this part) ----
# exact: Q and Q(omega) (Sage BrandtModule(p), hecke_matrix(q) for primes q <= QV, W = hecke_matrix(p)); the Q-irreducible Hecke factors of generic T = T2 + 3 T3 + 7 T5
# (charpoly squarefree), exact orbit weights, modular-symbols match (ModularSymbols(p, 2, sign=1).cuspidal_subspace().new_subspace()) at 167 and 1013;
# theta rows (S, D, S+, S-, 3 a_eta, a control, the trivial row) as float64 from exact integer theta series to n = NMAX (the agent's runs: NMAX = 16000).
# external inputs: compute/receipts/2026-10-26_hecke_generator/level_<p>.json (CM cells). Nothing is read from new-physics by this part.
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, datetime
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]); NMAX = int(sys.argv[3]); QV = int(sys.argv[4]) if len(sys.argv) > 4 else 61
NAME = "sector_split"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("SS_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "ss_exact_%d.json" % p)):
    raise SystemExit("ss_exact_%d.json already exists in %s: a rerun is a new dated folder (set SS_OUT); stop, do not overwrite" % (p, OUT))
LEVEL_JSON = os.path.join("compute", "receipts", "2026-10-26_hecke_generator", "level_%d.json" % p)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "ss_exact_%d.log" % p), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
lev = json.load(open(LEVEL_JSON))
xs = [int(a) for a in lev["CM"]]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
assert sum(QQ(1) / x for x in u) == QQ(p - 1) / 24
U = diagonal_matrix(QQ, u); Ui = U.inverse()
Nwin = p // 108
log("H = %d, CM cells %s (units %s), window N = %d" % (H, xs, [u[a] for a in xs], Nwin))
primes_q = [q for q in prime_range(2, QV + 1) if q != p]
T = {}
for q in primes_q: T[q] = Br.hecke_matrix(q)
W = Br.hecke_matrix(p)
log("Hecke matrices q <= %d and W = hecke_matrix(p) done" % QV)
chk = {}
one = vector(QQ, [1] * H)
chk["W^2 = 1"] = bool(W * W == 1)
chk["W permutation"] = bool(all(sorted(list(W.row(i))) == [0] * (H - 1) + [1] for i in range(H)))
chk["W U symmetric (W self-adjoint)"] = bool(W * U == (W * U).transpose())
chk["W T_q = T_q W, q <= %d" % QV] = bool(all(W * T[q] == T[q] * W for q in primes_q))
chk["T_q U symmetric"] = bool(all(T[q] * U == (T[q] * U).transpose() for q in primes_q))
chk["W 1 = 1 (Eisenstein in W=+1)"] = bool(W * one == one)
Wcells = [int(list(W.column(a)).index(1)) for a in xs]   # W e_a = e_{W(a)}
chk["W on CM cells"] = [int(a) for a in Wcells]
log(chk)
# --- T(n) for n <= QV from primes (Hecke recursion), column action
def Tn(n):
    R = identity_matrix(QQ, H)
    for (q, k) in factor(n):
        if q == p:
            R = R * W ** k; continue
        a, b = identity_matrix(QQ, H), T[q]
        if k == 1: R = R * b; continue
        for _ in range(k - 1): a, b = b, T[q] * b - q * a
        R = R * b
    return R
K3 = CyclotomicField(3); w3 = K3.gen()
P = vector(K3, [0] * H)
for k, a in enumerate(xs): P[a] += w3 ** k
x = U * P
WP = vector(K3, [0] * H)
for k, a in enumerate(xs): WP[Wcells[k]] += w3 ** k
chk["W x = U (W P) (W acts on P as on x)"] = bool(W * x == U * WP)
def ip(a, b): return (a * Ui * vector([c.conjugate() for c in b]))
chk["<1, x> (photon weight, exact)"] = str(ip(x, one))
xp = (x + W * x) / 2; xm = (x - W * x) / 2
# exact rows for n < QV from the full module
Sx, Dx, Spx, Smx = {}, {}, {}, {}
for n in range(1, QV):
    Tm = Tn(n)
    Sx[n] = ip(Tm * x, x); Dx[n] = ip(Tm * W * x, x); Spx[n] = ip(Tm * xp, xp); Smx[n] = ip(Tm * xm, xm)
chk["S, D, S+, S- rational (n < %d)" % QV] = bool(all(v in QQ for d in (Sx, Dx, Spx, Smx) for v in d.values()))
chk["S = S+ + S- (n < %d)" % QV] = bool(all(Sx[n] == Spx[n] + Smx[n] for n in Sx))
chk["D = S+ - S- (n < %d)" % QV] = bool(all(Dx[n] == Spx[n] - Smx[n] for n in Sx))
chk["<x+, x-> = 0"] = str(ip(xp, xm))
log("S(n), n<12:", [QQ(Sx[n]) for n in range(1, 12)])
log("D(n), n<12:", [QQ(Dx[n]) for n in range(1, 12)])
log("S+(n), n<12:", [QQ(Spx[n]) for n in range(1, 12)])
log("S-(n), n<12:", [QQ(Smx[n]) for n in range(1, 12)])
# a_eta: zeta_{Q(2^(1/3))} / zeta
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(NMAX)
aeta = [0] * (NMAX + 1)
for dd in range(1, NMAX + 1):
    mu = moebius(dd)
    if mu == 0: continue
    for m in range(1, NMAX // dd + 1): aeta[dd * m] += mu * zl[m - 1]
ffD = next((n for n in range(1, QV) if Dx[n] != 0), None)
chk["first n with D(n) != 0"] = ffD
chk["S+(n) = S-(n) = 3 a_eta(n) for n < first D != 0"] = bool(all(Spx[n] == 3 * aeta[n] and Smx[n] == 3 * aeta[n] for n in range(1, min(ffD or QV, QV))))
chk["S(n) = 6 a_eta(n): first failure"] = next((n for n in range(1, QV) if Sx[n] != 6 * aeta[n]), None)
# --- Hecke decomposition over Q (column subspaces), W on each, exact orbit weights
Tg = T[2] + 3 * T[3] + 7 * T[5]
cp = Tg.charpoly(); fac = cp.factor()
chk["generic T charpoly squarefree"] = bool(all(e == 1 for g, e in fac))
log("charpoly(T2+3T3+7T5) factor degrees:", sorted([g.degree() for g, e in fac]))
factors = []
tot = {1: 0, -1: 0}; totmass = 0
for g, e in fac:
    Kb = g(Tg).right_kernel_matrix().transpose()          # columns = basis of the factor
    d = Kb.ncols()
    WK = W * Kb
    sgn = 1 if WK == Kb else (-1 if WK == -Kb else 0)
    assert sgn != 0, "W not scalar on a factor"
    G = Kb.transpose() * Ui * Kb
    Pi = Kb * G.inverse() * Kb.transpose() * Ui
    wA = ip(Pi * x, Pi * x)
    eis = bool(Kb.rank() == 1 and (Pi * one == one))
    g2 = (Kb.transpose() * Ui * Kb).inverse() * (Kb.transpose() * Ui * T[2] * Kb)   # T2 restricted (column action)
    g2p = g2.charpoly()
    factors.append(dict(dim=int(d), W=int(sgn), weight=str(wA), weight_f=float(QQ(wA)), eisenstein=eis, T2poly=str(g2p)))
    if not eis:
        tot[sgn] += QQ(wA)
    totmass += QQ(wA)
chk["orbit weights rational and >= 0"] = bool(all(QQ(f["weight"]) >= 0 for f in factors))
chk["Eisenstein weight"] = [f["weight"] for f in factors if f["eisenstein"]]
chk["sum of weights (= S(1))"] = str(totmass)
chk["sum of weights, W=+1 cusp / W=-1 cusp"] = [str(tot[1]), str(tot[-1])]
chk["dims W=+1 cusp / W=-1 cusp"] = [sum(f["dim"] for f in factors if f["W"] == 1 and not f["eisenstein"]), sum(f["dim"] for f in factors if f["W"] == -1)]
chk["factors with zero weight (dims)"] = [f["dim"] for f in factors if QQ(f["weight"]) == 0 and not f["eisenstein"]]
# trivial row (Gross's e_D): P0 = sum e_{x_k}
P0 = vector(QQ, [0] * H)
for a in xs: P0[a] += 1
x0 = U * P0
x0c = x0 - (ip(x0, one) / ip(one, one)) * one                # cusp part (photon removed)
chk["W x0 = x0 (trivial row W-fixed)"] = bool(W * x0 == x0)
w0 = {1: 0, -1: 0}
for g, e in fac:
    Kb = g(Tg).right_kernel_matrix().transpose()
    sgn = 1 if W * Kb == Kb else -1
    G = Kb.transpose() * Ui * Kb
    Pi = Kb * G.inverse() * Kb.transpose() * Ui
    if not (Kb.rank() == 1 and Pi * one == one):
        w0[sgn] += QQ(ip(Pi * x0c, Pi * x0c))
chk["trivial row cusp weights W=+1 / W=-1"] = [str(w0[1]), str(w0[-1])]
log(chk)
# --- match to modular symbols newform factors: Atkin-Lehner and a_p
t1 = time.time()
MS = ModularSymbols(p, 2, sign=1).cuspidal_subspace().new_subspace()
dec = MS.decomposition()
msf = []
for F in dec:
    al = F.atkin_lehner_operator(p).matrix()
    alv = 1 if al == 1 else (-1 if al == -1 else 0)
    ap = F.hecke_matrix(p)
    apv = 1 if ap == 1 else (-1 if ap == -1 else 0)
    msf.append(dict(dim=int(F.dimension()), T2poly=str(F.hecke_polynomial(2)), AL=int(alv), a_p=int(apv)))
log("modular symbols factors: %d (%.1fs)" % (len(msf), time.time() - t1))
match = []
for f in factors:
    if f["eisenstein"]: continue
    m = [g for g in msf if g["T2poly"] == f["T2poly"]]
    match.append(dict(dim=f["dim"], W=f["W"], weight=f["weight"], n_ms=len(m), AL=[g["AL"] for g in m], a_p=[g["a_p"] for g in m]))
chk["Brandt factors matched to MS factors (unique T2 poly)"] = bool(all(mm["n_ms"] == 1 for mm in match))
chk["W eigenvalue == a_p (Hecke T_p) on every factor"] = bool(all(mm["n_ms"] == 1 and mm["W"] == mm["a_p"][0] for mm in match))
chk["W eigenvalue == -AL eigenvalue on every factor"] = bool(all(mm["n_ms"] == 1 and mm["W"] == -mm["AL"][0] for mm in match))
log("matching:", chk["Brandt factors matched to MS factors (unique T2 poly)"], chk["W eigenvalue == a_p (Hecke T_p) on every factor"], chk["W eigenvalue == -AL eigenvalue on every factor"])
# --- theta rows on the CM cells, and a random photon-free control vector
set_random_seed(20261026)
nonCM = [a for a in range(H) if a not in xs]
supp = sorted(sample(nonCM, 4))
rng = np.random.default_rng(int(20261026))
cv = rng.normal(size=int(4)); cv -= cv.mean()
cvq = [QQ(round(c * 1000)) / 1000 for c in cv]; cvq[-1] = -sum(cvq[:-1])
Wf = {a: int(list(W.column(a)).index(1)) for a in range(H)}
cls = sorted(set(xs) | set(supp) | set(Wf[a] for a in supp))
pairs = sorted(set((max(a, b), min(a, b)) for a in cls for b in cls))
log("control: support %s, coefficients %s, W(support) %s; theta pairs %d to n = %d" % (supp, cvq, [Wf[a] for a in supp], len(pairs), NMAX))
@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
th = {}
for (args, kw), val in theta_pair([(a, b, NMAX) for (a, b) in pairs]): th[(args[0], args[1])] = val
log("theta series done")
def M(a, b): return th[(max(a, b), min(a, b))]
# check M(n) against T(n) U on the CM block, n < QV
okM = all(M(a, b)[n] == (Tn(n) * U)[a, b] for n in range(1, min(QV, 30)) for a in xs for b in xs)
chk["theta M(n)_{ab} == (T(n) U)_{ab} on CM cells, n < 30"] = bool(okM)
okC = all(M(a, b)[n] == (Tn(n) * U)[a, b] for n in range(1, 20) for a in supp for b in cls)
chk["theta M(n) == T(n) U on control classes, n < 20"] = bool(okC)
# rows by components (exact integers / quarter integers): P = v_re + i v_im
vre = {}; vim = {}
for k, a in enumerate(xs):
    vre[a] = vre.get(a, 0) + QQ(w3 ** k + (w3 ** k).conjugate()) / 2
    vim[a] = vim.get(a, 0) + QQ((w3 ** k - (w3 ** k).conjugate()) / (2 * K3(-3).sqrt()))   # coefficient of sqrt(-3)
Wvre = {Wf[a]: c for a, c in vre.items()}; Wvim = {Wf[a]: c for a, c in vim.items()}
def quad(v1, v2, n): return sum(c1 * c2 * M(a, b)[n] for a, c1 in v1.items() for b, c2 in v2.items())
S = np.zeros(NMAX + 1); Dd = np.zeros(NMAX + 1); Sp = np.zeros(NMAX + 1); Sm = np.zeros(NMAX + 1)
S0 = np.zeros(NMAX + 1); CS = np.zeros(NMAX + 1); CD = np.zeros(NMAX + 1)
cvd = dict(zip(supp, cvq)); Wcvd = {Wf[a]: c for a, c in cvd.items()}
p0 = {a: 1 for a in xs}
exact_ok = True
for n in range(1, NMAX + 1):
    # P = vre + sqrt(-3) vim ; <P, M P> = vre M vre + 3 vim M vim ; <P, M WP> = vre M Wvre + 3 vim M Wvim (cross terms cancel, M symmetric real)
    s_ = quad(vre, vre, n) + 3 * quad(vim, vim, n)
    d_ = quad(vre, Wvre, n) + 3 * quad(vim, Wvim, n)
    S[n] = float(s_); Dd[n] = float(d_)
    Sp[n] = float((s_ + d_) / 2); Sm[n] = float((s_ - d_) / 2)
    if n < QV and (s_ != Sx[n] or d_ != Dx[n]): exact_ok = False
    S0[n] = float(quad(p0, p0, n))
    CS[n] = float(quad(cvd, cvd, n)); CD[n] = float(quad(cvd, Wcvd, n))
chk["theta rows == full-module rows (S, D), n < %d" % QV] = bool(exact_ok)
fD = next((n for n in range(1, NMAX + 1) if float(Dd[n]) != 0.0), None)
chk["theta: first n with D != 0 (n0)"] = fD
chk["theta: S+ = S- = 3 a_eta for all n < n0"] = bool(all(float(Sp[n]) == float(3 * aeta[n]) and float(Sm[n]) == float(3 * aeta[n]) for n in range(1, fD)))
chk["theta: S = 6 a_eta first failure"] = next((n for n in range(1, NMAX + 1) if float(S[n]) != float(6 * aeta[n])), None)
chk["control S(1), D(1)"] = [float(CS[1]), float(CD[1])]
chk["control: first n with S_v(n) != 0 besides 1, and D_v(1..5)"] = [next((n for n in range(2, NMAX + 1) if float(CS[n]) != 0.0), None), [float(CD[n]) for n in range(1, 6)]]
sig = np.zeros(NMAX + 1)
for n in range(1, NMAX + 1):
    m = n
    while m % p == 0: m //= p
    sig[n] = float(sigma(m, 1))
photon_w = float(QQ(len(xs) ** 2) / (QQ(p - 1) / 24))
S0c = S0 - photon_w * sig            # cusp part of the trivial row (G_0 - |sum P0|^2/mass * sigma'(n))
np.savez(os.path.join(OUT, "rows_%d.npz" % p), S=S, D=Dd, Sp=Sp, Sm=Sm, aeta=np.array([float(a) for a in aeta]), S0=S0, S0c=S0c, CS=CS, CD=CD,
         window=Nwin, NMAX=NMAX, p=p)
out = dict(p=int(p), H=int(H), CM=xs, window=int(Nwin), checks=chk, factors=factors, ms_factors=msf, match=match,
           control=dict(support=supp, coeffs=[str(c) for c in cvq]), seconds=float(time.time() - t0))
json.dump(out, open(os.path.join(OUT, "ss_exact_%d.json" % p), "w"), indent=1, default=str)
for k, v in chk.items(): log("CHECK", k, ":", v)
log("factors (dim, W, weight):", [(f["dim"], f["W"], f["weight"]) for f in factors])
log("match (dim, W, AL, a_p):", [(m["dim"], m["W"], m["AL"], m["a_p"]) for m in match])
log("done")

# ---- verdict rule for THIS part only (the identity and its sign), evaluated from the checks above; never set by hand ----
# The part-0 claims hold if: W^2 = 1, W permutation, W self-adjoint, W commutes with T_q, S = S+ + S-, D = S+ - S-, <x+, x-> = 0, all orbit weights rational and >= 0,
# Eisenstein weight 0, S+ = S- = 3 a_eta below the first n with D != 0, theta rows = full-module rows; and the SIGN is "W eigenvalue = +eps_f" (= a_p = -w_p) iff the
# modular-symbols match is unique on every factor and W == a_p and W == -AL on every factor (the orchestrator's eps_f = -a_f^W would instead need W == +AL).
core = ["W^2 = 1", "W permutation", "W U symmetric (W self-adjoint)", "W T_q = T_q W, q <= %d" % QV, "T_q U symmetric", "S = S+ + S- (n < %d)" % QV,
        "D = S+ - S- (n < %d)" % QV, "orbit weights rational and >= 0", "S+(n) = S-(n) = 3 a_eta(n) for n < first D != 0", "theta rows == full-module rows (S, D), n < %d" % QV]
ident = all(chk[k] is True or chk[k] == True for k in core) and chk["<x+, x-> = 0"] == "0" and chk["Eisenstein weight"] == ["0"] and chk["sum of weights (= S(1))"] == "6"
sign_plus = bool(chk["Brandt factors matched to MS factors (unique T2 poly)"] and chk["W eigenvalue == a_p (Hecke T_p) on every factor"] and chk["W eigenvalue == -AL eigenvalue on every factor"])
print("IDENTITY (part 0) at p = %d: %s ; sign W = a_p = -w_p = +eps_f: %s ; trivial row weight on W=-1 forms: %s" % (p, "holds" if ident else "FAILS", sign_plus, chk["trivial row cusp weights W=+1 / W=-1"][1]))
