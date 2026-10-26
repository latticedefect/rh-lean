# compute/sage/gross_waldspurger.sage -- driver for the Gross-Waldspurger experiment (run 2026-10-26; hints register C5 = H42, H58, with H57, and Tom's involution / golden-twist question).
# Usage (from the repository root, Sage on PATH):   sage compute/sage/gross_waldspurger.sage p [QV]        (p = 167 or 197; QV = Hecke primes q < QV, default 61)
#     the packaged run reproduced at packaging:   sage compute/sage/gross_waldspurger.sage 167      and      sage compute/sage/gross_waldspurger.sage 197
#     the agent's runs (the agent's logs record no command line; the script's Usage line is `sage ga_exact.sage p QV`, the logs show QV = 61, the default):
#         sage ga_exact.sage 167 | sage ga_exact.sage 197
# This file is the EXACT PART of the experiment and nothing else: the agent's ga_exact.sage (the body below) with the CM(-108) cells, the Hecke orbits over Q, the exact orbit weights of
# P_eta, P_0 (the trivial row) and x_1 (the j = 0 cell, D = -3), the W-sector masses, the identities I1, I2, I6 and the golden-twist (zeta_5 periods, Frob_2) checks, plus a rule
# for the identities (never set by hand). Everything else (the PARI central values, the Gross-Waldspurger ratios I3 / I4, the term distribution at 5003, the 5003 Hecke orbits,
# the D(N0) survey and the fit of I5) is the agent's scripts in compute/sage/gross_waldspurger/ (README.md there: run order, inputs, PARI precision), packaged without rerunning.
#   edits to ga_exact.sage (the body below is the agent's file with these and no other): (1) its first lines (comment, `import sys, json, time`, the argv line) are replaced by the preamble
#       here; (2) every output (ga_exact_<p>.json, ga_exact_<p>.log) goes to the output folder OUT = compute/receipts/<today>_gross_waldspurger, or the folder in the environment
#       variable GA_OUT, instead of the working directory; it REFUSES to overwrite an ga_exact_<p>.json already there (a rerun is a new dated folder); (3) stdout is also written to
#       OUT/ga_exact_<p>.log (the agent redirected stdout to that file); (4) the json is opened with os.path.join(OUT, ...); (5) the last block (the rule for THIS part only) is new.
# sha256 of the agent's ga_exact.sage: 5c6970d72382c9add7c1602c716d20217dcd5107016a26211dc71a99947c9fd2
# STATUS: the experiment was run once, by an agent in a scratch folder, script by script (2026-10-26, scratch files 09:42 to 10:17 EDT, "about 45 min" by the agent's count, at load 4-9). This driver was assembled when it was
# PACKAGED, and was then RE-EXECUTED at packaging (see the receipt's RUN.md for what it reproduced). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and
# are NOT touched by this file; the receipt's VERDICT is for the REGISTERED hypothesis (a), (b) and is not decided by this file except for the one clause of (a) the exact data decide
# (printed as "registered (a), clause 'w_f = 0 on every eps = -1 form'"). Sage may write gross_waldspurger.sage.py beside this file: delete it.
#
# ---- PROPOSAL (written before any run, 2026-10-26: proposal.md born 09:42:22, the first script run 09:43:58; the full text is receipts/2026-10-26_gross_waldspurger/proposal.md) ----
QUESTION   = ("Hints register C5 (H42, H58, with H57; LP 7.5 Potentials l.1156-1163 and 0.4 #3): the level weights w_f = |<P_eta, f>|^2/||f||^2 are central values, nonnegative, one root number; "
              "'Gross's vector e_D has zero component on every root-number -1 orbit (the golden pair at 167 ...)', measured 10-18 with no surviving script. Tom: 'the golden pair ... carries the "
              "matter and the root number -1'; 0.4 #3: the positive combination is 'the Davenport-Heilbronn shape that the collided pairs show'. At p = 167, 197 (reproducing the lost 10-18 "
              "measurement, with a receipt) and 5003: (a) is w_f = c_p * L(f x theta_eta, 1)/<f, f> with one constant c_p across all eigenforms f, and is w_f = 0 on every root-number -1 form, "
              "including the golden pair at 167? (b) the DH reading: at the level's off-line strip zeros (5003: Re 0.53-0.56, heights 7-11, per the 10-26 audit), how is S_p(rho) = sum_f w_f L(f, rho) "
              "distributed over its terms: a few comparable dominant terms cancelling, as in a Davenport-Heilbronn combination, or many? Tom (2026-10-26): 'run c4 and c5 something is missing', "
              "'and nothing in the involution or sheet swap', and (addendum) 'yeah but its' the phi golden twist the other non golder should be there'.")
HYPOTHESIS = ("Register: (a) exact to working precision at all three levels, with zero weight on eps = -1 forms (Gross's theorem plus the 10-18 measurement). (b) The record states only 'the "
              "Davenport-Heilbronn shape'; registered as: the off-line strip zeros are where two or three high-weight terms have comparable modulus and opposite phase. The agent's derivation "
              "before the run (proposal.md): the CM order is Z[6 omega] (disc -108, h = 3), its ring class field Q(omega, cbrt2) has group S_3, eta is the primitive cubic ring class character, "
              "rho = Ind eta the standard 2-dim representation; the three CM points carry 1 + rho; W = B(p) acts on them as Frob_p, a reflection, so D(1) = 0 and the W = +-1 masses are 3 / 3 "
              "(I1); P_0 = (T_3 - 1) T_2 x_1 / 3 (I2); Gross-Waldspurger for P_eta has w_f = c_p L(f x rho, 1)/(f, f) with the root number of L(f x rho, s) equal to +1 for EVERY f, so the "
              "hint's 'w_f = 0 on eps = -1' is predicted to FAIL (the golden weights (3/2)(1 +- 1/sqrt5) are already nonzero) while the ratio is constant; Galois equivariance w_{sigma f} = sigma(w_f) "
              "(I6); the DH reading predicted not to concentrate; D(N0) = 4 'always' predicted refuted.")
REFUTES    = ("(a-hint) The hint as stated: PASS if R_f is constant AND w_f(P_eta) = 0 on every eps_f = -1 form; the derivation predicts it FAILS on the second clause. (a-GW) The corrected statement: "
              "R_f constant over all f at 167 and 197 to relative 1e-6 after the functional-equation checks pass, R'_f (x_1) constant on eps = +1 with w_f(x_1) = 0 exactly on eps = -1, I2 exact; FAIL if "
              "R_f varies by more than 1e-3 or I2 fails. (b) PASS if at >= 3 of the 4 off-line zeros the top three |t_f| exceed half of sum |t_f| and the controls do not show it; FAIL if the top three "
              "are below half at >= 3 of 4, or the controls show the same concentration. (c1) golden = W = -1 is a dimension accident unless a Q(sqrt5) orbit appears at 197 / 5003; (c2) sigma: "
              "sqrt5 -> -sqrt5 maps w_{f+} to w_{f-} exactly; (c3) Tom's expectation of a non-golden partner is refuted if no Q(sqrt5) orbit exists at 197 / 5003 or the eps = -1 half is not "
              "carried by a single conjugate pair; (c4) (ii) o (i) = identity, W leaves every weight unchanged; (c5) 'D(N0) = 4 always' is refuted by any prime with D(N0) != 4. "
              "This driver (exact part): any of I1, I2, I6, the masses, or I5 at N0 failing at p = 167 or 197.")
NODES      = ["RH_BrandtTower_exists_cusp_spectral_data_full", "RH_BrandtProbe_exists_stripLevel_principal", "RH_BrandtProbe_brandt_rows_zeroFree_iff"]   # from the register's C5 block; proposal.md lists none
# ---- PARAMETERS AND PRECISION (this part) ----
# exact: Q and Q(omega) (Sage BrandtModule(p), hecke_matrix(q) for primes q < QV, W = hecke_matrix(p)); the Q-irreducible Hecke factors of generic T = T2 + 3 T3 + 7 T5 (charpoly
# squarefree, asserted); orbit weights exact in the Hecke field; Q(zeta_5) for the golden twist. The PARI central values (10 digits, after a 19-digit run stalled), the 5003 float64 eigenbasis
# and the D(N0) survey are the agent's separate scripts, not run here. External inputs: none (this part reads nothing outside the repository and nothing from new-physics).
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, datetime
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); QV = int(sys.argv[2]) if len(sys.argv) > 2 else 61
NAME = "gross_waldspurger"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("GA_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "ga_exact_%d.json" % p)):
    raise SystemExit("ga_exact_%d.json already exists in %s: a rerun is a new dated folder (set GA_OUT); stop, do not overwrite" % (p, OUT))
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "ga_exact_%d.log" % p), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
# ---- the agent's ga_exact.sage from here (its first lines -- the comment, `import sys, json, time`, `sys.stdout.reconfigure`, the argv line -- are above, edited) ----
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
U = diagonal_matrix(QQ, u); Ui = U.inverse()
# CM cells, D = -108 (optimal embeddings of Z[6 omega]: trace -6, norm 36, x/2, x/3 not in O)
def cm_count(i, c, Nn, divs):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(Nn + 1)
    m = 0
    for v in sv[Nn]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -c and not any((x / d) in O for d in divs): m += 1
    return m
xs = []
for i in range(H):
    m = cm_count(i, 6, 36, [2, 3])
    xs += [i] * (m // u[i])
xs.sort()
j0 = [i for i in range(H) if u[i] == 6]
log("H = %d, CM(-108) cells %s units %s; j=0 cell(s) %s; window N = %d" % (H, xs, [u[a] for a in xs], j0, p // 108))
assert len(xs) == 3 and len(set(xs)) == 3 and len(j0) == 1
primes_q = [q for q in prime_range(2, QV + 1) if q != p]
T = {q: Br.hecke_matrix(q) for q in primes_q}
W = Br.hecke_matrix(p)
Wc = {a: int(list(W.column(a)).index(1)) for a in range(H)}
log("W on CM cells:", [(a, Wc[a]) for a in xs], " W on j=0 cell:", Wc[j0[0]], " #W-fixed classes:", sum(1 for a in range(H) if Wc[a] == a))
def Tn(n):
    R = identity_matrix(QQ, H)
    for (q, k) in factor(n):
        if q == p: R = R * W ** k; continue
        a, b = identity_matrix(QQ, H), T[q]
        for _ in range(k - 1): a, b = b, T[q] * b - q * a
        R = R * b
    return R
K3 = CyclotomicField(3); w3 = K3.gen()
Peta = vector(K3, [0] * H)
for k, a in enumerate(xs): Peta[a] += w3 ** k
xeta = U * Peta
P0 = vector(QQ, [0] * H)
for a in xs: P0[a] += 1
x0 = U * P0
x1 = U * vector(QQ, [1 if i == j0[0] else 0 for i in range(H)])
one = vector(QQ, [1] * H)
def ip(a, b): return a * Ui * vector([c.conjugate() for c in b])
chk = {}
chk["<eta,eta>, <x0,x0>, <x1,x1>"] = [str(ip(xeta, xeta)), str(ip(x0, x0)), str(ip(x1, x1))]
chk["photon weights <1,x>: eta, x0, x1"] = [str(ip(xeta, one)), str(ip(x0, one)), str(ip(x1, one))]
WPeta = W * xeta
c = ip(WPeta, xeta.apply_map(lambda z: z.conjugate()))  # <W x_eta, conj x_eta>
chk["W x_eta = c * conj(x_eta): c"] = str(c / ip(xeta, xeta)) if WPeta == (c / ip(xeta, xeta)) * xeta.apply_map(lambda z: z.conjugate()) else "NO"
chk["D(1) = <x_eta, W x_eta>"] = str(ip(xeta, W * xeta))
chk["W x0 = x0, W x1 = x1"] = [bool(W * x0 == x0), bool(W * x1 == x1)]
# S(n), D(n) for n < QV; check D(n) = S(p n) in the module sense: <x, B(n) W x> vs <x, B(np) x> (same operator; exact)
S = {}; D = {}
for n in range(1, QV):
    Tm = Tn(n); S[n] = ip(Tm * xeta, xeta); D[n] = ip(Tm * W * xeta, xeta)
chk["S(n), n<=12"] = [str(S[n]) for n in range(1, 13)]
chk["D(n), n<=12"] = [str(D[n]) for n in range(1, 13)]
n0 = next((n for n in range(1, QV) if D[n] != 0), None)
chk["n0 = first n with D != 0; S(n0), D(n0), s+(n0), s-(n0)"] = [n0, str(S[n0]), str(D[n0]), str((S[n0] + D[n0]) / 2), str((S[n0] - D[n0]) / 2)] if n0 else None
# CM block of B(n0) (M = T(n) U, integer counts) in the sorted CM order, and of B(n) for n < n0 (circulant check)
Mb = lambda n: [[int((Tn(n) * U)[a, b]) for b in xs] for a in xs]
chk["CM block of T(n)U, n = 1..n0"] = {n: Mb(n) for n in range(1, (n0 or 2) + 1)}
# ---- identity I2: x0 versus (T3 - 1) T2 x1 / 3 (several conventions)
cands = {"(T3-1)T2 x1": (T[3] - 1) * T[2] * x1, "(T3^t-1)T2^t x1": (T[3].transpose() - 1) * T[2].transpose() * x1,
         "U(T3-1)T2 U^-1 x1": U * (T[3] - 1) * T[2] * Ui * x1}
res = {}
for k, v in cands.items():
    # is x0 proportional to v, or to v minus its photon part plus multiple of photon?
    lam = None
    for i in range(H):
        if v[i] != 0: lam = x0[i] / v[i]; break
    res[k] = dict(proportional=bool(lam is not None and x0 == lam * v), lam=str(lam),
                  support=[i for i in range(H) if v[i] != 0])
chk["I2: x0 vs Hecke image of x1"] = res
log(chk)
# ---- Hecke orbits over Q
Tg = T[2] + 3 * T[3] + 7 * T[5]
fac = Tg.charpoly().factor()
assert all(e == 1 for g, e in fac)
orbits = []
for g, e in fac:
    F = NumberField(g, 't') if g.degree() > 1 else QQ
    tt = F.gen() if g.degree() > 1 else -g[0]
    Kb = (Tg.change_ring(F) - tt).right_kernel_matrix()
    assert Kb.nrows() == 1
    v = Kb.row(0)
    sgnW = (W * v)[0] / v[0] if v[0] != 0 else None
    for i in range(H):
        if v[i] != 0: sgnW = (W * v)[i] / v[i]; break
    eig = {}
    for q in [2, 3, 5, 7, 11, 13]:
        if q == p: continue
        Tv = T[q] * v
        i = next(i for i in range(H) if v[i] != 0)
        eig[q] = Tv[i] / v[i]
        assert Tv == eig[q] * v
    vv = v * Ui * v
    def wt(xr, xi):   # x = xr + omega xi (rational vectors); returns |<x, v>|^2 / <v, v> in F
        al = xr * Ui * v; be = xi * Ui * v
        return (al ** 2 - al * be + be ** 2) / vv
    # x_eta = U P, P = sum omega^k e_k  -> xr, xi
    xr = vector(QQ, [0] * H); xi = vector(QQ, [0] * H)
    for k, a in enumerate(xs):
        z = w3 ** k
        # omega^k = r + s omega
        r, s_ = z.list() if hasattr(z, "list") else (z, 0)
        xr[a] += u[a] * QQ(r); xi[a] += u[a] * QQ(s_)
    weta = wt(xr, xi); w0 = wt(x0, vector(QQ, [0] * H)); w1 = wt(x1, vector(QQ, [0] * H))
    eis = bool(g.degree() == 1 and eig[2] == 3)
    a2poly = eig[2].minpoly() if g.degree() > 1 else polygen(QQ) - eig[2]
    sub2 = [str(L[0].polynomial()) for L in F.subfields(2)] if g.degree() > 1 else []
    def tr(z): return z.trace() if g.degree() > 1 else z
    emb = []
    if g.degree() > 1:
        for phi in F.embeddings(RealField(60)):
            emb.append(dict(a2=float(phi(eig[2])), a3=float(phi(eig[3])), a5=float(phi(eig[5])), a7=float(phi(eig[7])),
                            w_eta=float(phi(weta)), w_P0=float(phi(w0)), w_x1=float(phi(w1))))
    else:
        emb.append(dict(a2=float(eig[2]), a3=float(eig[3]), a5=float(eig[5]), a7=float(eig[7]), w_eta=float(weta), w_P0=float(w0), w_x1=float(w1)))
    # identity I2 per orbit: w(P0) = kappa * a2^2 (a3-1)^2 * w(x1)
    ratio = (w0 / (eig[2] ** 2 * (eig[3] - 1) ** 2 * w1)) if (w1 != 0 and eig[2] != 0 and eig[3] != 1) else None
    orbits.append(dict(dim=int(g.degree()), W=int(sgnW), eisenstein=eis, a2_minpoly=str(a2poly), quadratic_subfields=sub2,
                       w_eta=str(weta), w_eta_minpoly=str(weta.minpoly()) if g.degree() > 1 else str(weta),
                       mass_eta=str(tr(weta)), mass_P0=str(tr(w0)), mass_x1=str(tr(w1)),
                       w_P0_zero=bool(w0 == 0), w_x1_zero=bool(w1 == 0),
                       I2_ratio=str(ratio) if ratio is not None else None, I2_ratio_rational=bool(ratio in QQ) if ratio is not None else None,
                       embeddings=emb))
    log("orbit dim %d W %+d eis %s a2 %s | mass eta %s P0 %s x1 %s | quad subfields %s | I2 ratio %s" % (
        g.degree(), sgnW, eis, a2poly, tr(weta), tr(w0), tr(w1), sub2, ratio))
    if g.degree() == 2:
        log("   w_eta =", weta, " minpoly", weta.minpoly(), " in terms of sqrt5:", [ (phi(weta), phi(eig[2])) for phi in F.embeddings(QQbar)])
massW = {1: 0, -1: 0}
for o in orbits:
    if not o["eisenstein"]: massW[o["W"]] += QQ(o["mass_eta"])
chk["eta mass W=+1 / W=-1 (cusp)"] = [str(massW[1]), str(massW[-1])]
# zeta_5 periods vs golden a2
Z5 = CyclotomicField(5); z = Z5.gen()
per = [z + z ** 4, z ** 2 + z ** 3]
sig2 = Z5.hom([z ** 2])
chk["zeta5 periods are roots of x^2+x-1"] = [bool(q ** 2 + q - 1 == 0) for q in per]
chk["Frob2 (z->z^2) swaps the periods"] = bool(sig2(per[0]) == per[1] and sig2(per[1]) == per[0])
chk["Frob2 on sqrt5 = 2(z+z^4)+1"] = str(sig2(2 * per[0] + 1) / (2 * per[0] + 1))
json.dump(dict(p=p, H=H, CM=xs, j0=j0, checks=chk, orbits=orbits, seconds=time.time() - t0), open(os.path.join(OUT, "ga_exact_%d.json" % p), "w"), indent=1, default=str)
for k, v in chk.items(): log("CHECK", k, ":", v)
log("done")

# ---- rule for THIS part only (the exact identities), evaluated from the data above; never set by hand ----
# Holds iff: <eta,eta> = <x0,x0> = <x1,x1> = 6; P_eta photon-free; I1: W x_eta = c conj(x_eta) with c of order 3, D(1) = 0, W fixes exactly one CM cell and swaps the other two, the cusp
# eta mass is exactly 3 on W = +1 and 3 on W = -1, W x0 = x0, W x1 = x1; I2: x0 = (T3 - 1) T2 x1 / 3 as vectors and w(P0) = a2^2 (a3 - 1)^2 w(x1) / 9 on every orbit with w(x1) != 0, both
# weights 0 on every W = -1 orbit; I6 (golden twist): the zeta_5 periods are the roots of x^2 + x - 1, Frob_2 swaps them and sends sqrt5 to -sqrt5, and an orbit with a2-polynomial x^2 + x - 1 (167)
# has w_eta with minimal polynomial x^2 - 3x + 9/5 (so sigma: w -> 3 - w); I5 at the first window break: n0 = floor(p/108) + 1, D(n0) = 2 r_K(108 n0 - p) and S(n0) - 6 a_eta(n0) = 2 a_eta(108 n0 - p).
# Reported separately, because it is the registered hypothesis (a), second clause and the exact data decide it: whether the eta weight is 0 on every W = -1 cusp orbit.
cn = c / ip(xeta, xeta)
N0 = p // 108 + 1; mm = 108 * N0 - p
Meta = mm + N0 + 2
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(Meta)
aeta = [0] * (Meta + 1)
for dd in range(1, Meta + 1):
    mu = moebius(dd)
    if mu == 0: continue
    for m_ in range(1, Meta // dd + 1): aeta[dd * m_] += mu * zl[m_ - 1]
rK = lambda m_: sum(kronecker(-3, d) for d in divisors(m_)) if m_ > 0 else 0
okr = {}
okr["<eta,eta> = <x0,x0> = <x1,x1> = 6 (hmass)"] = bool(chk["<eta,eta>, <x0,x0>, <x1,x1>"] == ["6", "6", "6"])
okr["P_eta photon-free: <1, x_eta> = 0"] = bool(chk["photon weights <1,x>: eta, x0, x1"][0] == "0")
okr["I1: W x_eta = c conj(x_eta), c of order 3"] = bool(chk["W x_eta = c * conj(x_eta): c"] != "NO" and cn.multiplicative_order() == 3)
okr["I1: D(1) = 0"] = bool(chk["D(1) = <x_eta, W x_eta>"] == "0")
okr["I1: W fixes exactly one CM cell and swaps the other two"] = bool(sum(1 for a in xs if Wc[a] == a) == 1 and all(Wc[a] in xs for a in xs))
okr["I1: cusp eta mass 3 on W = +1 and 3 on W = -1"] = bool(chk["eta mass W=+1 / W=-1 (cusp)"] == ["3", "3"])
okr["W x0 = x0 and W x1 = x1"] = bool(chk["W x0 = x0, W x1 = x1"] == [True, True])
okr["I2: x0 = (T3 - 1) T2 x1 / 3 as vectors"] = bool(chk["I2: x0 vs Hecke image of x1"]["(T3-1)T2 x1"]["proportional"] and chk["I2: x0 vs Hecke image of x1"]["(T3-1)T2 x1"]["lam"] == "1/3")
okr["I2: w(P0) = a2^2 (a3 - 1)^2 w(x1)/9 on every orbit with w(x1) != 0; both 0 on W = -1 orbits"] = bool(all(
    (o["I2_ratio"] == "1/9") if o["W"] == 1 else (o["w_P0_zero"] and o["w_x1_zero"]) for o in orbits))
okr["Eisenstein orbit has eta weight 0"] = bool(all(o["mass_eta"] == "0" for o in orbits if o["eisenstein"]))
gold = [o for o in orbits if o["dim"] == 2 and o["a2_minpoly"] == "x^2 + x - 1"]
okr["I6: zeta_5 periods are roots of x^2 + x - 1, Frob_2 swaps them, sqrt5 -> -sqrt5"] = bool(chk["zeta5 periods are roots of x^2+x-1"] == [True, True] and chk["Frob2 (z->z^2) swaps the periods"] is True and chk["Frob2 on sqrt5 = 2(z+z^4)+1"] == "-1")
okr["I6: golden orbit (if present at this p) has w_eta with minimal polynomial x^2 - 3x + 9/5, mass 3"] = bool(all(o["w_eta_minpoly"] == "x^2 - 3*x + 9/5" and o["mass_eta"] == "3" for o in gold))
n0 = chk["n0 = first n with D != 0; S(n0), D(n0), s+(n0), s-(n0)"][0]
okr["I5: first n with D != 0 is N0 = floor(p/108) + 1"] = bool(n0 == N0)
okr["I5: D(N0) = 2 r_K(108 N0 - p)"] = bool(mm > 0 and D[N0] == 2 * rK(mm))
okr["I5: S(N0) - 6 a_eta(N0) = 2 a_eta(108 N0 - p)"] = bool(mm > 0 and S[N0] - 6 * aeta[N0] == 2 * aeta[mm])
ident = all(okr.values())
reg_a2 = [o for o in orbits if (not o["eisenstein"]) and o["W"] == -1 and o["mass_eta"] != "0"]
for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
print("IDENTITIES (exact part) at p = %d: %s ; N0 = %d, m = 108 N0 - p = %d, D(N0) = %s, S(N0) = %s, 2 r_K(m) = %s ; registered (a), clause 'w_f = 0 on every eps = -1 form': %s (eta mass on the W = -1 cusp orbits: %s)" % (
    p, "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_), N0, mm, D[N0], S[N0], 2 * rK(mm),
    "REFUTED" if reg_a2 else "holds", [(o["dim"], o["mass_eta"]) for o in orbits if (not o["eisenstein"]) and o["W"] == -1]))
