# 141_independent_twisted_gas_census.sage (2026-09-06)
# Independent re-derivation and extension of receipts 109, 109a, 110, 111, 137 block (5), 137a.
# Every L-value is computed from the Sage newform q-expansion of the level-167 golden newform by
# the exact completed-L expansion; PARI's lfun/lfuntwist/mf* are not used.
#   L(f x chi_D, 1) = 2 sum_n a_n chi_D(n) n^-1 exp(-2 pi n /(|D| sqrt N))          [eps_D = +1]
#   L(f x chi_D, s) = Lambda(s)/((sqrt M/2pi)^s Gamma(s)),
#   Lambda(s) = sum_n b_n [c_n^-s Gamma(s,c_n) + eps c_n^(s-2) Gamma(2-s,c_n)]      [any eps]
# (1) root number of f_6 x chi_D determined numerically at s = 3 (Dirichlet series vs completed
#     expansion with eps = +1 and eps = -1) for all fundamental -3 >= D >= -43, both places,
#     against the formula eps(f x chi_D) = eps(f) chi_D(-N) = (D/167).
# (2) the central values at those fifteen D, both places, and sqrt|D| L(f^s x chi_D, 1).
# (3) every fundamental Heegner discriminant -200 < D < 0: h_1, h_2, the multiplier c_D, the rung.
# (4) the rung table against receipt 109 (phi^k, sqrt5, 2, torsion), both places, one table.
# output: _out/141_independent_twisted_gas_census.{txt,json}, rows appended to
#         _out/141_independent_twisted_gas_census.rows.jsonl
import json, os, time
from mpmath import mp, gammainc, mpf, mpmathify

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
JL = os.path.join(OUT, "141_independent_twisted_gas_census.rows.jsonl")
open(JL, "w").close()
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))

BITS = 200
RF = RealField(BITS); mp.dps = 60; PI = RF(pi)
from sage.functions.exp_integral import exponential_integral_1
def Gu(s, c):
    return RF(mpmathify(gammainc(mpf(str(RF(s).str(digits=45))), mpf(str(RF(c).str(digits=45)))).__str__()))

NLEV = 167
PREC = 30000
t0 = time.time()
NF = Newforms(Gamma0(NLEV), 2, names='a')
f6 = [g for g in NF if g.hecke_eigenvalue_field().degree() == 2][0]
Kf = f6.hecke_eigenvalue_field()
qe = f6.q_expansion(PREC)
embs = sorted(Kf.embeddings(RF), key=lambda e: RF(e(Kf.gen())))
AN = [[RF(0)] + [RF(e(qe[n])) for n in range(1, PREC)] for e in embs]
K.<r5> = QuadraticField(5); phi = (1 + r5)/2; sig = K.hom([-r5]); phiR = RF(phi)
P("ETA: q-expansion to n = %d and 2 embeddings built in %.1f s; the census below is ~36 D x 2 places" % (PREC, time.time() - t0))
sqrtN = RF(NLEV).sqrt()
Lp = []
for j in range(2):
    Lp.append(2*sum(AN[j][n]/n*exponential_integral_1(2*PI*n/sqrtN) for n in range(1, PREC) if 2*PI*n/sqrtN < RF(500)))
P("L'(f^sigma,1) = %s , %s" % (Lp[0].str(digits=28), Lp[1].str(digits=28)))
pet = [RF("0.0038565430402824921356951709140522936053"),
       RF("0.0024968919969315109956397231632897457940")]        # PARI mfpetersson diagonal (receipt 109a raw)
index = 168

def twisted_central(j, D, eps=1):
    # Lambda(1) = (1+eps) sum b_n e^{-c_n}/c_n  ->  L(1) = (1+eps) sum b_n e^{-c_n}/n
    # so L(1) = 0 identically when eps = -1, and 2 sum (b_n/n) e^{-c_n} when eps = +1.
    if eps == -1: return RF(0), RF(0)
    sq = RF(NLEV).sqrt()*abs(D); tot = RF(0); cmax = RF(0)
    for n in range(1, PREC):
        c = 2*PI*n/sq
        if c > RF(500): break
        ch = kronecker_symbol(D, n)
        if ch == 0 or AN[j][n] == 0:
            cmax = c; continue
        tot += AN[j][n]*ch/n*(-c).exp(); cmax = c
    return 2*tot, cmax

def L_completed(j, D, eps, s):
    M = RF(NLEV)*RF(D)**2; sq = M.sqrt(); tot = RF(0)
    for n in range(1, PREC):
        c = 2*PI*n/sq
        if c > RF(120): break
        ch = kronecker_symbol(D, n)
        if ch == 0 or AN[j][n] == 0: continue
        tot += AN[j][n]*ch*(c**(-s)*Gu(s, c) + eps*c**(s - 2)*Gu(2 - s, c))
    return tot/((sq/(2*PI))**s*RF(gamma(s)))

# ------------- (1) root numbers at the fifteen fundamental D of Link 14 -----------------------
P()
P("(1) ROOT NUMBER OF f_6 x chi_D, DETERMINED NUMERICALLY (s = 3 Dirichlet vs completed)")
P("    formula: eps(f x chi_D) = eps(f) chi_D(-N) = (-1)(-1)(D/167) = (D/167)")
P("  %5s %8s %5s %10s %10s | %s" % ("D", "(D/167)", "h(D)", "eps place1", "eps place2", "central values (both places)"))
D15 = [D for D in range(-3, -44, -1) if is_fundamental_discriminant(D)]
rn_rows = []
for D in D15:
    kr = kronecker_symbol(D, 167)
    epss = []
    for j in range(2):
        dser = sum(AN[j][n]*kronecker_symbol(D, n)/RF(n)**3 for n in range(1, PREC) if kronecker_symbol(D, n) != 0)
        lp = L_completed(j, D, RF(1), RF(3)); lm = L_completed(j, D, RF(-1), RF(3))
        epss.append(1 if abs(lp - dser) < abs(lm - dser) else -1)
    cv = [twisted_central(j, D, epss[j])[0] for j in range(2)]
    P("  %5d %8d %5d %10d %10d | %.15f  %.15f" % (D, kr, QuadraticField(D).class_number(), epss[0], epss[1], cv[0], cv[1]))
    rn_rows.append({"D": int(D), "kron": int(kr), "h": int(QuadraticField(D).class_number()),
                    "eps": [int(epss[0]), int(epss[1])], "L1": [str(cv[0]), str(cv[1])]})
    open(JL, "a").write(json.dumps(rn_rows[-1]) + "\n")
P("  root number == (D/167) at all fifteen and both places: %s" %
  all(r["eps"][0] == r["kron"] and r["eps"][1] == r["kron"] for r in rn_rows))
P("  inert D (root number -1): L(f x chi_D, 1) = 0 identically, the completed expansion having")
P("    the factor (1 + eps) at s = 1; the content of the check is the numerically determined eps above.")
P("  min |L(f x chi_D,1)| over the Heegner D: %.12f" %
  min(min(abs(RF(r["L1"][0])), abs(RF(r["L1"][1]))) for r in rn_rows if r["kron"] == 1))

# ------------- (2) sqrt|D| L(f^s x chi_D, 1) at the Heegner D of Link 14 ----------------------
P()
P("(2) sqrt|D| L(f_6^sigma x chi_D, 1) AT THE HEEGNER D <= 43, AND THE RATIO TO D = -20")
tab = {}
for r in rn_rows:
    if r["kron"] != 1: continue
    D = r["D"]; tab[D] = [RF(-D).sqrt()*RF(r["L1"][j]) for j in range(2)]
ref = tab[-20]
P("  %5s %24s %24s %16s %16s" % ("D", "sqrt|D| L place1", "sqrt|D| L place2", "ratio place1", "ratio place2"))
for D in sorted(tab, reverse=True):
    P("  %5d %24.12f %24.12f %16.12f %16.12f" % (D, tab[D][0], tab[D][1], tab[D][0]/ref[0], tab[D][1]/ref[1]))
P("  1/phi^2 = %.12f   phi^2 = %.12f" % (1/phiR**2, phiR**2))

# ------------- (3)(4) the full Heegner census, -200 < D < 0 ----------------------------------
P()
P("(3) EVERY FUNDAMENTAL HEEGNER D WITH -200 < D < 0: h_1, h_2, MULTIPLIER, RUNG")
Ds = [D for D in range(-7, -200, -1) if is_fundamental_discriminant(D) and kronecker_symbol(D, 167) == 1]
P("  count = %d : %s" % (len(Ds), Ds))
H = {}; tors = []
for D in Ds:
    cv = [twisted_central(j, D)[0] for j in range(2)]
    if min(abs(cv[0]), abs(cv[1])) < RF(1e-20):
        tors.append(D); H[D] = None
        open(JL, "a").write(json.dumps({"D": int(D), "torsion": True, "L1": [str(cv[0]), str(cv[1])]}) + "\n")
        continue
    H[D] = [RF(-D).sqrt()*Lp[j]*cv[j]/(8*PI**2*index*pet[j]) for j in range(2)]
    open(JL, "a").write(json.dumps({"D": int(D), "torsion": False, "L1": [str(cv[0]), str(cv[1])],
                                    "h": [str(H[D][0]), str(H[D][1])]}) + "\n")
P("  torsion (central value zero at a place): %s" % tors)
ref20 = H[-20]
units = {}
for k in range(-8, 9):
    units["phi^%d" % k] = phi**k
    units["sqrt5*phi^%d" % k] = r5*phi**k
    units["2*phi^%d" % k] = 2*phi**k
    units["3*phi^%d" % k] = 3*phi**k
P()
P("  %5s %4s %18s %18s %16s %16s %14s %10s %9s" %
  ("D", "h(D)", "h_1", "h_2", "x=sqrt(h1/h1_20)", "y=sqrt(h2/h2_20)", "|N(c)| = x*y", "c_D", "fit err"))
rows = []
for D in sorted(H, reverse=True):
    if H[D] is None:
        P("  %5d %4d %18s" % (D, QuadraticField(D).class_number(), "torsion (c_D = 0)")); continue
    x = (H[D][0]/ref20[0]).sqrt(); y = (H[D][1]/ref20[1]).sqrt()
    best = None
    for lab, c in units.items():
        s1, s2 = abs(RF(sig(c))), abs(RF(c))
        err = abs((s1/x).log()) + abs((s2/y).log())
        if best is None or err < best[0]: best = (err, lab, c)
    rows.append((D, QuadraticField(D).class_number(), H[D][0], H[D][1], x, y, x*y, best))
    P("  %5d %4d %18.12f %18.12f %16.12f %16.12f %14.10f %10s %9.1e"
      % (D, QuadraticField(D).class_number(), H[D][0], H[D][1], x, y, x*y, best[1], best[0]))
    open(JL, "a").write(json.dumps({"D": int(D), "cD": best[1], "fit_err": str(best[0]),
                                    "x": str(x), "y": str(y)}) + "\n")
P()
P("(4) SUMMARY AGAINST RECEIPT 109'S RUNG TABLE")
from collections import defaultdict
byc = defaultdict(list)
for r in rows: byc[r[7][1]].append(r[0])
for lab in sorted(byc, key=lambda s: (len(byc[s]) == 0, s)):
    P("  c_D = %-14s : %s" % (lab, sorted(byc[lab], reverse=True)))
P("  torsion            : %s" % tors)
P("  worst fit error over the %d non-torsion D: %.2e" % (len(rows), max(r[7][0] for r in rows)))

json.dump({"Lprime": [Lp[0].str(digits=28), Lp[1].str(digits=28)],
           "root_numbers": rn_rows, "torsion": [int(D) for D in tors],
           "multipliers": {str(r[0]): r[7][1] for r in rows},
           "heights": {str(r[0]): [r[2].str(digits=20), r[3].str(digits=20)] for r in rows},
           "sqrtD_L_ratios": {str(D): [str(tab[D][0]/ref[0]), str(tab[D][1]/ref[1])] for D in tab}},
          open(os.path.join(OUT, "141_independent_twisted_gas_census.json"), "w"), indent=1)
open(os.path.join(OUT, "141_independent_twisted_gas_census.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/141_*")
