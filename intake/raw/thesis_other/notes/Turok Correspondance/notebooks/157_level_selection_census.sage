# Turok notebook 157 (2026-09-07) — copy of thesis receipt `05_brandt_hamiltonian/sage/30_level_selection_census.sage`; outputs in _out/ under this notebook's name.
# 157_level_selection_census.sage (2026-09-07)
# Ch5 5.4 (Theorem 1.6.L) and 5.4.5 (the curve route) against the gas variables: a census of named
# exact quantities at every prime 11 <= p < 400, and the lepton Banach equation solved at every level.
# Extends 05_brandt_hamiltonian/sage/04a_six_conditions_theorem_16L.sage, 03e_four_level_tower.sage,
#         05_hamiltonian_gap_ihara.sage; 07_mass_spectrum/sage/86_golden_points_are_critical_line_temperatures.sage;
#         11_qm_brandt_arithmetic/sage/143_tie_together_local_global.sage.
# CLAUDE.md warning carried verbatim: "lepton-level selection (Ch5 5.4.5's curve route IS the principle;
# the flow adds none - don't fit rules to four points)."  Nothing below fits a rule to four points: every
# named quantity is evaluated at all 74 primes and the number of primes sharing each property is reported.
# Hypotheses registered before the run:
#   H1 Z_p(1) - H is a unit fraction at exactly 2 of the primes with det(I-B) != 0        predict HOLDS (23, 197)
#   H2 golden closure (T^2+T-1) | charpoly holds at 8 of 74 primes                        predict ~8
#   H3 no single named quantity is shared by exactly {167,197,263,349} and nothing else    predict HOLDS
#   H4 the muon equation (b=144/13, c=3/13, digits fixed) run at every level p reproduces
#      the PDG muon mass at p = 263 alone, to within the PDG bar                           predict HOLDS
#   H5 the same for the tau (b=305/18, c=33/46) at p = 349 alone                           predict WEAKER
#      (the PDG tau bar is 6.8e-5 relative, so more levels may survive)
#   H6 N_B6 = 144 at p = 167 alone among ALL 74 primes, not only the genus-14 shortlist   predict HOLDS
#   H7 the Krein signature (#lam>0, #lam<0) of B_2(p) is (8,7) at 167, (11,12) at 263,
#      (15,14) at 349 (11_qm/162), and no property picks the tower                        predict HOLDS
# output: _out/157_level_selection_census.txt / .json
import json, os

lines = []
def P(s=""):
    print(s); lines.append(str(s))

out = {}
RF = RealField(300)
Px = PolynomialRing(QQ, 'x'); x = Px.gen()
Ru = PolynomialRing(QQ, 'v'); v = Ru.gen()
QA = x**2 + x - 1
PRIMES = [p for p in prime_range(11, 400)]
phi = (1 + RF(5).sqrt()) / 2
LOGPHI = phi.log()
ME = RF("0.51099895069")
MMU, DMU = RF("105.6583755"), RF("0.0000023")
MTAU, DTAU = RF("1776.86"), RF("0.12")

P("HYPOTHESES (registered before the run)")
P("  H1 Z_p(1)-H a unit fraction at exactly 2 primes (23, 197)      predict HOLDS")
P("  H2 golden closure at 8 of 74 primes                            predict ~8")
P("  H3 no named quantity picks out exactly {167,197,263,349}       predict HOLDS")
P("  H4 muon equation at every level: PDG mass only at p = 263      predict HOLDS")
P("  H5 tau equation at every level: PDG bar is loose, more survive predict WEAKER")
P("")

def Nb(Bm, k):
    Hn = Bm.nrows()
    pk_2, pk_1 = identity_matrix(ZZ, Hn), matrix(ZZ, Bm)
    if k == 0:
        return Hn
    if k == 1:
        return int(Bm.trace())
    for _ in range(2, k + 1):
        pk_2, pk_1 = pk_1, Bm * pk_1 - 2 * pk_2
    return int(pk_1.trace())

rows = []
for p in PRIMES:
    BM = BrandtModule(p)
    B = matrix(ZZ, BM.hecke_matrix(2)); Hn = B.nrows()
    cp = B.charpoly(x)
    cp1, dcp1 = cp(1), cp.derivative()(1)
    Z1 = (-Hn + dcp1 / cp1) if cp1 != 0 else None
    unit_frac = (Z1 is not None and Z1.numerator().abs() == 1)
    golden = (cp % QA == 0)
    goldmult = 0
    cc = cp
    while cc % QA == 0:
        goldmult += 1; cc = cc // QA
    # det(I - B - B^2) exactly from the charpoly: prod(lam^2+lam-1) = (-1)^H * resultant(cp, QA)/lc
    gnorm = ZZ((-1)**Hn * cp.resultant(QA))
    npos = sum(1 for r0, _ in cp.roots(AA) if r0 > 0)
    nneg = sum(1 for r0, _ in cp.roots(AA) if r0 < 0)
    nzero = int(Hn) - npos - nneg
    Up = matrix(ZZ, BM.hecke_matrix(p))
    invol = (Up * Up == identity_matrix(ZZ, Hn))
    Np = ZZ((Hn + Up.trace()) / 2) if invol else None
    Nm = ZZ((Hn - Up.trace()) / 2) if invol else None
    rows.append({"p": int(p), "H": int(Hn), "mod12": int(p % 12), "genus": int(Hn - 1),
                 "s1": int(B.trace()), "s2": int((B**2).trace()), "s3": int((B**3).trace()),
                 "s4": int((B**4).trace()), "NB6": int(Nb(B, 6)),
                 "det_I_minus_B": int(cp1), "Z1_minus_H": str(Z1) if Z1 is not None else None,
                 "unit_fraction": bool(unit_frac), "golden": bool(golden), "gold_mult": int(goldmult),
                 "det_I_minus_B_minus_B2": int(gnorm),
                 "Np": int(Np) if Np is not None else None, "Nm": int(Nm) if Nm is not None else None,
                 "krein": int(Np - Nm) if Np is not None else None,
                 "npos": int(npos), "nneg": int(nneg), "nzero": int(nzero),
                 "cp": cp})

P("(1) THE CENSUS, 11 <= p < 400 (%d primes)" % len(rows))
P("   p    H  m12 gen  s1   s2   s3    NB6    det(I-B)   Z_p(1)-H        unit?  gold  det(I-B-B^2)      N+  N-  Krein  (pos,neg,0)")
for r in rows:
    P("  %4d %3d  %2d %3d %3d %4d %4d %7d %10d  %-16s %-5s %-5s %16d %4s %3s %5s"
      % (r["p"], r["H"], r["mod12"], r["genus"], r["s1"], r["s2"], r["s3"], r["NB6"],
         r["det_I_minus_B"], r["Z1_minus_H"], r["unit_fraction"], (str(r["gold_mult"]) if r["golden"] else "-"),
         r["det_I_minus_B_minus_B2"], r["Np"], r["Nm"], r["krein"])
      + "  (%d,%d,%d)" % (r["npos"], r["nneg"], r["nzero"]))

# ---------------- (2) how many primes share each named property ----------------
P("")
P("(2) HOW MANY PRIMES SHARE EACH NAMED PROPERTY")
def cnt(pred):
    s = [r["p"] for r in rows if pred(r)]
    return len(s), s
props = [
    ("p = 11 mod 12 (both special curves ss)", lambda r: r["mod12"] == 11),
    ("golden closure (T^2+T-1 | charpoly)", lambda r: r["golden"]),
    ("golden closure with multiplicity >= 2", lambda r: r["gold_mult"] >= 2),
    ("det(I-B) = 0", lambda r: r["det_I_minus_B"] == 0),
    ("Z_p(1)-H is a unit fraction", lambda r: r["unit_fraction"]),
    ("genus = 14", lambda r: r["genus"] == 14),
    ("N_B6 = 144", lambda r: r["NB6"] == 144),
    ("N_B6 a perfect square", lambda r: ZZ(r["NB6"]).is_square()),
    ("Krein index (N+ - N-) = +11", lambda r: r["krein"] == 11),
    ("N+ = 18 = h(E_7)", lambda r: r["Np"] == 18),
    ("s1 = 4", lambda r: r["s1"] == 4),
    ("det(I-B-B^2) = 0", lambda r: r["det_I_minus_B_minus_B2"] == 0),
    ("11 | det(I-B-B^2)", lambda r: r["det_I_minus_B_minus_B2"] % 11 == 0),
    ("Krein signature (pos,neg) = (8,7)", lambda r: (r["npos"], r["nneg"]) == (8, 7)),
    ("Krein signature pos - neg = +1", lambda r: r["npos"] - r["nneg"] == 1),
    ("Krein signature pos - neg = -1", lambda r: r["npos"] - r["nneg"] == -1),
]
for nm, f in props:
    n, s = cnt(f)
    P("  %-42s : %2d primes  %s" % (nm, n, s if n <= 14 else str(s[:14]) + " ..."))
tower = {167, 197, 263, 349}
P("  any listed property whose prime set is exactly the tower {167,197,263,349}: %s"
  % [nm for nm, f in props if set(cnt(f)[1]) == tower])
P("  Krein signature at the four tower levels: %s"
  % [(r["p"], r["npos"], r["nneg"]) for r in rows if r["p"] in tower])
P("  N_B6 at 163, 167, 173, 181 (Ch5 5.4.2 Condition 6 table): %s"
  % [(r["p"], r["NB6"]) for r in rows if r["p"] in (163, 167, 173, 181)])
out["census"] = [{k: (str(vv) if k == "cp" else vv) for k, vv in r.items()} for r in rows]
out["property_counts"] = {nm: cnt(f)[1] for nm, f in props}

# ---------------- (3) the lepton Banach equation at every level ----------------
P("")
P("(3) THE LEPTON BANACH EQUATION RUN AT EVERY LEVEL (b, c, digits FIXED from Ch7 7.3.1c)")
def delta_of(dig):
    return sum(RF(dig[k]) / RF(240)**(k + 1) for k in range(len(dig)))
MU = {"name": "muon", "b": QQ(144) / 13, "c": QQ(3) / 13,
      "digits": [0, -1, -22, 35, 9, -85, -53, 116], "p": 263, "m": MMU, "dm": DMU}
TA = {"name": "tau", "b": QQ(305) / 18, "c": QQ(33) / 46,
      "digits": [0, -21, -34, -49, 89, -103, -116, 86], "p": 349, "m": MTAU, "dm": DTAU}

def solve_level(cp, Hn, b, c, dl):
    bb = RF(b) + dl; cc = RF(c)
    def F(n):
        xx = phi**n
        return bb + cc * (RF(-Hn) + xx * RF(cp.derivative()(xx)) / RF(cp(xx)))
    lo, hi = bb - RF("0.3"), bb + RF("0.3")
    f = lambda n: n - F(n)
    assert f(lo) < 0 and f(hi) > 0
    for _ in range(400):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2

for L in [MU, TA]:
    dl = delta_of(L["digits"])
    P("  %s: b = %s, c = %s, delta = %s, PDG %s +- %s MeV"
      % (L["name"], L["b"], L["c"], dl.str(digits=18), L["m"].str(digits=12), L["dm"].str(digits=3)))
    res = []
    for r in rows:
        n = solve_level(r["cp"], r["H"], L["b"], L["c"], dl)
        m = ME * phi**n
        dev = (m - L["m"]) / L["dm"]
        res.append((r["p"], n, m, dev))
    res.sort(key=lambda z: abs(z[3]))
    P("    ten levels closest to the PDG mass (deviation in PDG sigma):")
    P("       p       n*                         mass, MeV                dev / sigma")
    for z in res[:10]:
        P("     %4d  %s  %s  %s" % (z[0], z[1].str(digits=18), z[2].str(digits=16), z[3].str(digits=8)))
    within1 = [z[0] for z in res if abs(z[3]) <= 1]
    within3 = [z[0] for z in res if abs(z[3]) <= 3]
    P("    levels within 1 PDG sigma: %s ; within 3 sigma: %s" % (within1, within3))
    P("    the framework's level %d: n* = %s, mass = %s MeV, dev = %s sigma"
      % (L["p"], [z[1] for z in res if z[0] == L["p"]][0].str(digits=18),
         [z[2] for z in res if z[0] == L["p"]][0].str(digits=16),
         [z[3] for z in res if z[0] == L["p"]][0].str(digits=8)))
    out["banach_" + L["name"]] = {"delta": dl.str(digits=30),
        "rows": [{"p": int(z[0]), "n": z[1].str(digits=25), "mass": z[2].str(digits=20),
                  "dev_sigma": z[3].str(digits=12)} for z in sorted(res, key=lambda w: w[0])],
        "within_1_sigma": [int(q) for q in within1], "within_3_sigma": [int(q) for q in within3]}

os.makedirs("_out", exist_ok=True)
open("_out/157_level_selection_census.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/157_level_selection_census.json", "w"), indent=1)
