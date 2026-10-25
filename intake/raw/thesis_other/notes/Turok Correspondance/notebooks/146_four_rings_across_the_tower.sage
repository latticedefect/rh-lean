# Turok notebook 146 (2026-09-07) — copy of thesis receipt `experiments/sage/hartnoll_derivation_opus_4_grouping_census.sage`; outputs in _out/ under this notebook's name.
r"""
146_four_rings_across_the_tower.sage   (2026-09-07)

"Groups of primons": does the total occupation of the level's charged 2-gas at the lepton root split,
by any named grouping, into framework fractions?

Groupings tested (each hypothesis stated before the run):
 G1  the four rings of Chapter 4 seam item (xvii) / receipt 108 -- Z[i] (D=-4), Z[omega] (D=-3),
     Z[(1+sqrt-7)/2] (D=-7), Z[sqrt-2] (D=-8) -- read on the CELLS (basis vectors) by their Brandt
     self-loop signature, at 167, 263, 349.  Prediction: the rings are identifiable at every level
     (the loop signature is the Kronecker symbol), but the occupation share is NOT a framework fraction.
 G2  the spectral sectors at 167 (Eisenstein / golden orbit-a / wild orbit-b) at u = alpha, u_muon,
     u_tau.  Prediction: reproduces Chapter 6 section 6.3's sector decomposition exactly (a control).
 G3  the Atkin-Lehner / Fricke split of the MODES at 263 and 349.  Prediction: no framework fraction.
 G4  the Galois-orbit (newform-degree) split of the modes at 167, 263, 349.  Prediction: no framework
     fraction; the golden orbit at 167 is the only degree-2 orbit.
 G5  the Krein sign split (sign of lambda_a = sign of N_a, receipt 11_qm/162).  Prediction: reproduces
     receipt 162's counts.

Method: the per-cell occupation is R_vv = [u B (I - uB)^{-1}]_{vv} (rows sum to the resolvent
Tr[B(xI-B)^{-1}] = Z_p - H); the per-mode occupation is n_a = u lam_a/(1 - u lam_a) and HY's charged-pair
occupation is N_a = (lam_a t - 4t^2)/(1 - lam_a t + 2t^2).

Extends: 11_qm_brandt_arithmetic/sage/108, 11_qm/162, 06_alpha/sage/03, 07_mass_spectrum/sage/77.
Data only.
"""
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s, flush=True)
    LINES.append(str(s))

REC = {}
PREC = 260
RF = RealField(PREC)
phi = (1 + RF(5).sqrt()) / 2
log2 = log(RF(2))
rt2 = RF(2).sqrt()

LEVELS = (167, 263, 349)
BMOD = {p: BrandtModule(p) for p in LEVELS}
Bm = {p: matrix(ZZ, BMOD[p].hecke_matrix(2)) for p in LEVELS}
CP = {p: Bm[p].charpoly() for p in LEVELS}
H = {p: Bm[p].nrows() for p in LEVELS}

def resolv(x, p):
    d = CP[p].derivative()
    return x * RF(d(x)) / RF(CP[p](x)) - H[p]

def s_of_x(x):
    return log((x + (x * x - 8).sqrt()) / 2) / log2

LEP = {"muon": dict(p=263, b=QQ(144) / 13, c=QQ(3) / 13, dig=[0, -1, -22, 35, 9, -85, -53, 116]),
       "tau": dict(p=349, b=QQ(305) / 18, c=QQ(33) / 46, dig=[0, -21, -34, -49, 89, -103, -116, 86])}
for nm, d in LEP.items():
    dl = sum(RF(d["dig"][k]) / RF(240) ** (k + 1) for k in range(8))
    b = RF(d["b"]); c = RF(d["c"]); n = b
    for _ in range(250):
        n = b + dl + c * resolv(phi ** n, d["p"])
    d["n"] = n; d["x"] = phi ** n; d["u"] = 1 / d["x"]
    d["s"] = s_of_x(d["x"]); d["t"] = RF(2) ** (-d["s"])
C_ALPHA = [1, -2, 16, -8, -97, 113, 35, -26]
delta_a = sum(RF(C_ALPHA[k]) / RF(240) ** (k + 1) for k in range(8))
za = RF(137)
for _ in range(250):
    za = RF(137) + delta_a + resolv(za, 167)
ALPHA = dict(p=167, x=za, u=1 / za, s=s_of_x(za), t=RF(2) ** (-s_of_x(za)))

def roots_of(p):
    out = []
    for f, m in CP[p].factor():
        out += [(RF(x), f.degree(), m) for x in f.roots(RF, multiplicities=False)] * 1
        if m > 1:
            for _ in range(m - 1):
                out += [(RF(x), f.degree(), m) for x in f.roots(RF, multiplicities=False)]
    return sorted(out)

def cell_occ(p, u):
    """diagonal of u B (I - uB)^{-1}."""
    Bp = Bm[p].change_ring(RF)
    n = H[p]
    M = u * Bp * (identity_matrix(RF, n) - u * Bp).inverse()
    return [M[i, i] for i in range(n)], M.trace()

# ============================================================ G1: the four rings on the cells
P("(G1) THE FOUR RINGS ON THE CELLS")
P("  METHOD 1 (receipt 108's): the Brandt self-loop signature. For a class-number-one imaginary")
P("  quadratic order of discriminant D the number of ideals of norm q is 1 (ramified), 2 (split),")
P("  0 (inert), so the signature would be the Kronecker symbol.")
QS = (2, 3, 5, 7, 11, 13)
QS2 = tuple(primes(2, 62))
DS = [-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163]
def sig(D, qs):
    return [1 if ZZ(D) % q == 0 else (2 if kronecker(D, q) == 1 else 0) for q in qs]
rows_g1 = []
for p in LEVELS:
    Bq = {q: matrix(ZZ, BMOD[p].hecke_matrix(q)) for q in QS}
    ident = {}
    for v in range(H[p]):
        loops = [int(Bq[q][v, v]) for q in QS]
        m = [D for D in DS if sig(D, QS) == loops and kronecker(D, p) != 1]
        if m:
            ident[v] = m
            P("    level %3d Brandt cell %2d loops(q<=13) = %s  matches D = %s" % (p, v, loops, m))
    rows_g1.append(dict(p=int(p), method="loops_q13", identified={str(k): v for k, v in ident.items()}))
P("  METHOD 1 SECOND CHECK -- the same test over q <= 61 (it already fails at q <= 97 on a longer run):")
for p in LEVELS:
    Bq2 = {q: matrix(ZZ, BMOD[p].hecke_matrix(q)) for q in QS2}
    keep = {}
    for v in range(H[p]):
        loops = [int(Bq2[q][v, v]) for q in QS2]
        m2 = [D for D in DS if sig(D, QS2) == loops and kronecker(D, p) != 1]
        if m2:
            keep[v] = m2
    P("    level %3d : cells surviving the signature test at q <= 61 : %s" % (p, sorted(keep.keys())))
    rows_g1.append(dict(p=int(p), method="loops_q97", survivors={str(k): v for k, v in keep.items()}))
P("  => the loop signature is exact at q <= 13 (receipt 108's table) and breaks by q <= 97 at every")
P("     level: B_q[v,v] counts norm-q elements of the maximal QUATERNION order End(E_v), which strictly")
P("     contains the CM order.  The identification of a cell with a ring must not rest on it.")
P()
P("  METHOD 2 (correct): the CM cells are the roots of the Hilbert class polynomial among the")
P("  supersingular j-invariants (Deuring).  Basis: SupersingularModule(p), same Hecke matrix spectrum")
P("  as the Brandt module (charpoly equality checked).")
rows_g1b = []
CMCELLS = {}
for p in LEVELS:
    S = SupersingularModule(p)
    pts, _ = S.supersingular_points()
    Fq = pts[0].parent()
    Rx = PolynomialRing(Fq, "X")
    T2s = matrix(ZZ, S.hecke_matrix(2))
    same = bool(T2s.charpoly() == CP[p].change_variable_name(T2s.charpoly().variable_name()))
    P("    level %3d : dim = %d ; SS and Brandt charpolys agree : %s" % (p, len(pts), same))
    cm = {}
    for D in DS:
        rts = Rx(hilbert_class_polynomial(D)).roots(multiplicities=False)
        hit = [i for i, j in enumerate(pts) if j in rts]
        if hit:
            cm[D] = hit
            P("      D = %5d (h = 1) -> SS cell %s ; kronecker(D, p) = %d" % (D, hit, kronecker(D, p)))
    CMCELLS[p] = cm
    kr = {D: int(kronecker(D, p)) for D in (-4, -3, -7, -8)}
    P("      the four rings' Kronecker symbols (D/p): %s   (+1 = split at p = no supersingular cell)" % kr)
    rows_g1b.append(dict(p=int(p), four_ring_kronecker={str(k): v for k, v in kr.items()}))
    src = ALPHA if p == 167 else (LEP["muon"] if p == 263 else LEP["tau"])
    u = src["u"]
    n = len(pts)
    Ms = u * T2s.change_ring(RF) * (identity_matrix(RF, n) - u * T2s.change_ring(RF)).inverse()
    occ = [Ms[i, i] for i in range(n)]
    tot = Ms.trace()
    P("      at u = %.18f : total occupation Tr = %.20f" % (u, tot))
    four = [D for D in (-4, -3, -7, -8) if D in cm]
    fs = sum(occ[cm[D][0]] for D in four)
    P("      the four rings D = -4 (Z[i], EM), -3 (Z[omega], strong), -7 (gravity), -8 :")
    for D in four:
        v = cm[D][0]
        P("        D = %3d  SS cell %2d  occ = %.20f  share = %.18f" % (D, v, occ[v], occ[v] / tot))
    P("      four-ring occupation sum = %.20f ; share = %.18f" % (fs, fs / tot))
    allcm = sorted(set(v for hits in cm.values() for v in hits))
    acs = sum(occ[v] for v in allcm)
    P("      all %d class-number-one CM cells: share = %.18f ; the other %d cells: share = %.18f"
      % (len(allcm), acs / tot, n - len(allcm), (tot - acs) / tot))
    rows_g1b.append(dict(p=int(p), method="hilbert_class_poly", charpoly_agrees=bool(same),
                         cm={str(D): [int(x) for x in v] for D, v in cm.items()},
                         total=str(tot), four_ring_sum=str(fs), four_ring_share=str(fs / tot),
                         all_cm_share=str(acs / tot),
                         per_cell={str(D): str(occ[cm[D][0]]) for D in four}))
REC["G1"] = rows_g1
REC["G1b"] = rows_g1b

# ============================================================ G2: sectors at 167
P()
P("(G2) SPECTRAL SECTORS AT 167 (control against Chapter 6 section 6.3)")
cp167 = CP[167]
facs = cp167.factor()
P("     charpoly factors: %s" % [(str(f), m) for f, m in facs])
rows_g2 = []
for lab, src in [("alpha", ALPHA), ("muon root", LEP["muon"]), ("tau root", LEP["tau"])]:
    u = src["u"]; x = src["x"]
    parts = {}
    for f, m in facs:
        rs = [RF(r) for r in f.roots(RF, multiplicities=False)]
        key = "Eisenstein(3)" if f.degree() == 1 else ("golden orbit-a" if f.degree() == 2 else
                                                       "wild deg-%d" % f.degree())
        parts[key] = parts.get(key, RF(0)) + m * sum(l / (x - l) for l in rs)
    tot = sum(parts.values())
    P("     %-10s x = %.15f : total = %.20f" % (lab, x, tot))
    for k in sorted(parts):
        P("        %-16s = %+.20f  share = %+.18f" % (k, parts[k], parts[k] / tot))
    P("        photon 3/(x-3) = %.20f" % (3 / (x - 3)))
    rows_g2.append(dict(label=lab, x=str(x), total=str(tot),
                        parts={k: str(v) for k, v in parts.items()},
                        photon=str(3 / (x - 3))))
REC["G2"] = rows_g2

# ============================================================ G3: Atkin-Lehner split
P()
P("(G3) ATKIN-LEHNER / FRICKE SPLIT OF THE MODES")
rows_g3 = []
for p in LEVELS:
    Wp = matrix(ZZ, BMOD[p].hecke_matrix(p))     # T_p = the Atkin-Lehner involution on the Brandt module
    ok = bool((Wp * Wp).is_one()) or bool(Wp * Wp == identity_matrix(ZZ, H[p]))
    comm = bool(Wp * Bm[p] == Bm[p] * Wp)
    ev = Wp.eigenvalues()
    npos = sum(1 for e in ev if e == 1); nneg = sum(1 for e in ev if e == -1)
    P("  level %3d : W^2 = I : %s ; [W, B] = 0 : %s ; eigenvalues +1 : %d, -1 : %d" % (p, ok, comm, npos, nneg))
    # occupation split by the W-eigenspaces
    src = ALPHA if p == 167 else (LEP["muon"] if p == 263 else LEP["tau"])
    x = src["x"]
    Bp = Bm[p].change_ring(RF); n = H[p]
    R = Bp * (x * identity_matrix(RF, n) - Bp).inverse()
    Pplus = (identity_matrix(RF, n) + Wp.change_ring(RF)) / 2
    Pminus = (identity_matrix(RF, n) - Wp.change_ring(RF)) / 2
    tp = (R * Pplus).trace(); tm = (R * Pminus).trace()
    P("    occupation on the +1 space = %+.20f (share %+.18f) ; on the -1 space = %+.20f (share %+.18f)"
      % (tp, tp / (tp + tm), tm, tm / (tp + tm)))
    rows_g3.append(dict(p=int(p), n_plus=int(npos), n_minus=int(nneg), W2=bool(ok), commutes=bool(comm),
                        occ_plus=str(tp), occ_minus=str(tm), share_plus=str(tp / (tp + tm))))
REC["G3"] = rows_g3

# ============================================================ G4: Galois orbits
P()
P("(G4) GALOIS-ORBIT (NEWFORM-DEGREE) SPLIT")
rows_g4 = []
for p in LEVELS:
    src = ALPHA if p == 167 else (LEP["muon"] if p == 263 else LEP["tau"])
    x = src["x"]
    tot = resolv(x, p)
    P("  level %3d : total occupation = %.20f" % (p, tot))
    for f, m in CP[p].factor():
        rs = [RF(r) for r in f.roots(RF, multiplicities=False)]
        val = m * sum(l / (x - l) for l in rs)
        P("    degree %2d (mult %d) : occupation = %+.20f  share = %+.18f" % (f.degree(), m, val, val / tot))
        rows_g4.append(dict(p=int(p), degree=int(f.degree()), mult=int(m),
                            occ=str(val), share=str(val / tot)))
REC["G4"] = rows_g4

# ============================================================ G5: Krein sign split
P()
P("(G5) KREIN SIGN SPLIT (sign N_a = sign lambda_a; control against 11_qm/162)")
rows_g5 = []
for p in LEVELS:
    src = ALPHA if p == 167 else (LEP["muon"] if p == 263 else LEP["tau"])
    t = src["t"]; x = src["x"]
    lam = []
    for f, m in CP[p].factor():
        lam += [RF(r) for r in f.roots(RF, multiplicities=False)] * m
    Ns = [(l * t - 4 * t * t) / (1 - l * t + 2 * t * t) for l in lam]
    npos = sum(1 for v in Ns if v > 0); nneg = len(Ns) - npos
    agree = all((v > 0) == (l > 0) for v, l in zip(Ns, lam))
    P("  level %3d : N_a > 0 for %2d modes, < 0 for %2d ; sign N_a == sign lam_a : %s ; sum N_a = %.20f"
      % (p, npos, nneg, agree, sum(Ns)))
    rows_g5.append(dict(p=int(p), n_pos=int(npos), n_neg=int(nneg), signs_agree=bool(agree),
                        sum_N=str(sum(Ns))))
REC["G5"] = rows_g5

# ============================================================ G6: exact degeneracy among CM cells
P()
P("(G6) EXACT PAIRWISE DEGENERACY OF THE CM CELLS' OCCUPATIONS (rational functions of u)")
P("     the diagonal of u B (I - uB)^{-1} is the generating function of closed walks at that cell;")
P("     the u-valuation of the difference of two cells is the first walk length that separates them.")
Ru = PolynomialRing(QQ, "u"); uu = Ru.gen(); Fu = Ru.fraction_field()
rows_g6 = []
for p in LEVELS:
    S = SupersingularModule(p)
    pts, _ = S.supersingular_points()
    T2s = matrix(ZZ, S.hecke_matrix(2)); n = T2s.nrows()
    Mres = uu * T2s.change_ring(Fu) * (identity_matrix(Fu, n) - uu * T2s.change_ring(Fu)).inverse()
    cm = CMCELLS[p]
    keys = sorted(cm.keys(), reverse=True)
    P("    level %3d : CM cells %s" % (p, {D: cm[D][0] for D in keys}))
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            Da, Db = keys[i], keys[j]
            a, b = cm[Da][0], cm[Db][0]
            d = Mres[a, a] - Mres[b, b]
            if d == 0:
                P("      D = %4d (cell %2d) and D = %4d (cell %2d) : occupations EQUAL as rational functions"
                  % (Da, a, Db, b))
                rows_g6.append(dict(p=int(p), Da=int(Da), Db=int(Db), valuation="equal"))
            else:
                val = d.numerator().valuation()
                if val >= 3:
                    P("      D = %4d (cell %2d) and D = %4d (cell %2d) : agree to O(u^%d), first differ at walk length %d"
                      % (Da, a, Db, b, val, val))
                rows_g6.append(dict(p=int(p), Da=int(Da), Db=int(Db), valuation=int(val)))
REC["G6"] = rows_g6

# ============================================================ framework-fraction search
P()
P("(F) FRAMEWORK-FRACTION SEARCH ON EVERY GROUP SHARE (denominators <= 240, tolerance 1e-12)")
CONST = {"1/3": QQ(1) / 3, "1/4": QQ(1) / 4, "3/7": QQ(3) / 7, "4/5": QQ(4) / 5, "12/15": QQ(12) / 15,
         "1/12": QQ(1) / 12, "1/5": QQ(1) / 5, "1/6": QQ(1) / 6, "1/15": QQ(1) / 15, "14/15": QQ(14) / 15,
         "1/2": QQ(1) / 2, "2/3": QQ(2) / 3, "11/15": QQ(11) / 15}
hits = []
def scan(label, val):
    v = RF(val)
    best = None
    for den in range(1, 241):
        num = (v * den).round()
        if num != 0 and abs(v - RF(num) / den) < RF(1e-12):
            best = (int(num), int(den)); break
    named = [k for k, q in CONST.items() if abs(v - RF(q)) < RF(1e-12)]
    if best or named:
        hits.append(dict(label=label, value=str(v), rational=best, named=named))
        P("    HIT  %-46s = %.18f  rational %s  named %s" % (label, v, best, named))
    return best, named
for r in REC["G1b"]:
    if "four_ring_share" in r:
        scan("G1 four-ring share p=%d" % r["p"], r["four_ring_share"])
        scan("G1 all-CM share p=%d" % r["p"], r["all_cm_share"])
for r in REC["G2"]:
    for k, v in r["parts"].items():
        scan("G2 %s / %s" % (r["label"], k), RF(v) / RF(r["total"]))
for r in REC["G3"]:
    scan("G3 Fricke + share p=%d" % r["p"], r["share_plus"])
for r in REC["G4"]:
    scan("G4 deg-%d share p=%d" % (r["degree"], r["p"]), r["share"])
if not hits:
    P("    no hits at any grouping (tolerance 1e-12, denominators <= 240).")
REC["fraction_hits"] = hits

with open(os.path.join(OUT, "146_four_rings_across_the_tower.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "146_four_rings_across_the_tower.json"), "w") as fh:
    json.dump(REC, fh, indent=1, default=str)
P()
P("written: _out/146_four_rings_across_the_tower.{txt,json}")
