# Put every door of dag/ROUTES.md in one family by its hypotheses (first rule that matches), and name the remark.pdf items
# that would feed that family's open input.  Rules are on the hypothesis text (Lean names), checked in order.
import json, sys, re, collections
doors = json.load(open(sys.argv[1]))
FAM = [  # (family, regex on name + hypotheses, remark items that feed it)
 ("one-sided reader (Landau)", r"OneSided|errK|dilMult|tailFun|oneSided|V305|Mertens|mertens|dilAvg|errP", "5, 6 (the sign: 'Guinand-Weil had the sign'; qN = M^k + R sign-only)"),
 ("per-zero Hecke / power levels (tower)", r"Kerr|Winding|slitVar|\^ k\)|ℓ \^ ρ|power_levels|winding", "11 (pigeonhole on F_{q^n}/F_q), 19 (choice of tower)"),
 ("golden field = icosian layer", r"GoldenChain|PFLevelG|GoldenRH|GoldenResidue|goldenReg|chi5|goldenEulerProduct|dedekindGolden|Golden\.zeta|Icosian|icosian|Shot\.zeta_ne_zero_of_golden", "8, 9 (totally definite; Siegel mass), 11/19 (Q(sqrt5) = first layer of the 5-cyclotomic tower)"),
 ("other field's Weil form (GRH input)", r"PFLevelK|PFLevelE|WeilCriterionK|WeilCriterionE|DedekindGaussian|EisChain|regularizedL|photonTower|Chi\b|weilFormK|weilFormChi", "20 (GRH), 15 (across Hecke characters)"),
 ("Brandt / Hecke / Ramanujan (definite theta lifts)", r"Brandt|brandt|Ramanujan|ramanujan|Hecke|hecke|CompanionUnitary|Companion|EsTower|Eichler|eichler|FLT|HeckeMatch|BrandtCert|Cascade|cascade|congruence", "8, 9, 18 (lifts between definite groups, Siegel mass, congruences between lifts and forms)"),
 ("Arakelov / Riemann-Roch / Hodge count", r"RiemannRoch|WeilRR|Hodge|hodge|NegPlane|noNegPlane|Door1|count|Count|Realisation|realisation|TowerLimit", "13 (Bost slope inequality)"),
 ("Lee-Yang / de Bruijn / Li / Ruelle", r"LeeYang|leeYang|deBruijn|DeBruijn|liCoeff|LiXi|Ruelle|ruelle|siteProd|xiLine|realRooted|Primon|primon|Ising|ising|Polya|polya|Jensen|jensen|Hurwitz", "none"),
 ("operator / spectral (Hilbert-Polya)", r"BerryKeating|Operator|operator|Spectral|spectral|SelfAdjoint|selfAdjoint|unitary|Unitary|Hamiltonian|Laplac|Schrodinger|Dirac", "none"),
 ("Connes-vS / prolate (Weil positivity on [1/lam, lam])", r"ConnesVS|Prolate|prolate|lamStar|qWeil|Sonin|sonin", "4, 6 (W(1_S) >= 0 at one scale)"),
 ("fold rungs / zero-free abscissa (bootstrap)", r"RungDefinite|RungMap|FoldStep|ZeroFreeAbove|OrbitDefinite|completedRung|NoSplit|CollapseRung|rungMagic|RungMagic", "4 (bootstrap), 6"),
 ("Weil-form positivity on windows (live path family)", r"weilForm|PFLevel|IsWindow|poleMoment|StatPos|WeilParity|PhotonFree|NullWindow|WidenShell|CrossBound|Horn|LevinsonStep|Cross|Kneg|Kpos|WeilMagic|RungDefinite|RungMap|FoldStep|ZeroFreeAbove|Fib\.|PrimeStep|FreeStep|PFL|weil|Weil|Throat|ShellWindow|GroundState|Ground|Band|cosTransform|archKernel|Sheet|Born|Gram|Window", "4, 6, 7 (W(1_S) >= 0 by a determinant; W(1_(0,1] + X^eta 1_(0,1/X]) >= 0; GGP-period determinants)"),
 ("zero-free region / zero location stated directly", r"IsNontrivialZero|riemannZeta|xi\b|Xi\.|halfStrip|zero|Zero", "6 (zero-free right of 1 - eta), then the bootstrap (4)"),
]

OVERRIDE = {  # the doors no rule placed, read one by one (hypotheses in doors_vs_remark.tsv)
 "RH.riemann_hypothesis": ("root (rests on the open widen_core_ge_three)", "-"),
 "DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound": ("Mellin reader, two-sided", "5"),
 "RH.Collab.Mellin.riemannHypothesis_of_twisted_bound": ("Mellin reader, two-sided", "5"),
 "RH.Sections.riemannHypothesis_of_approx": ("Mellin reader, two-sided", "5"),
 "RH.Bootstrap.riemannHypothesis_of_far": ("Weil-form positivity on windows (live path family)", "4, 6, 7"),
 "RH.Plans.DoorWiden.rh_of_margin_induction": ("Weil-form positivity on windows (live path family)", "4, 6, 7"),
 "RH.WiringPass.riemannHypothesis_of_dilationStep": ("Weil-form positivity on windows (live path family)", "4, 6, 7"),
 "RH.WiringPass.riemannHypothesis_of_S3": ("Weil-form positivity on windows (live path family)", "4, 6, 7"),
 "RH.WiringPass.riemannHypothesis_of_S3_above_cut": ("Weil-form positivity on windows (live path family)", "4, 6, 7"),
 "RH.WiringAuto.door_426": ("Weil-form positivity on windows (live path family)", "4, 6, 7"),
 "RH.CoinDoor.riemannHypothesis_of_flips_pay": ("zero counting", "none"),
 "RH.DeepRH.zeta_pole_corrected_door": ("Euler product on Re s > 1/2 (Deep RH)", "none"),
 "ZetaPoleDoor.door": ("Euler product on Re s > 1/2 (Deep RH)", "none"),
 "ZetaPoleDoor.zeta_pole_corrected_door": ("Euler product on Re s > 1/2 (Deep RH)", "none"),
 "RH.GrossKeatingHeight.riemannHypothesis_of_gkHeight": ("Arakelov / Riemann-Roch / Hodge count", "13; 2-3 (CM)"),
 "RH.GrossKeatingHeight.riemannHypothesis_of_heightHalf": ("Arakelov / Riemann-Roch / Hodge count", "13; 2-3 (CM)"),
 "RH.Paths.SpecZ.rh_of_specZCohomology": ("Arakelov / Riemann-Roch / Hodge count", "13; footnote 5 (F_1, Borger)"),
 "RH.Hub.mathlibRH_imp_thesisRH": ("hypothesis is RH itself", "20 (the claimed theorem)"),
 "RH.WiringAuto.door_10": ("hypothesis is RH itself", "20 (the claimed theorem)"),
 "RH.WiringAuto.door_116": ("hypothesis is RH itself", "20 (the claimed theorem)"),
 "RH.WiringAuto.door_330": ("hypothesis is RH itself", "20 (the claimed theorem)"),
 "RH.WiringAuto.door_402": ("hypothesis is RH itself", "20 (the claimed theorem)"),
 "RH.WiringAuto.door_422": ("hypothesis is RH itself", "20 (the claimed theorem)"),
 "RH.JitterbugStates.riemannHypothesis_of_cuboct_lines": ("other field's Weil form (GRH input)", "20 (GRH), 15"),
 "RH.JitterbugStates.riemannHypothesis_of_triangle_state": ("other field's Weil form (GRH input)", "20 (GRH), 15"),
 "RH.LeechLock.riemannHypothesis_of_leechLock": ("Brandt / Hecke / Ramanujan (definite theta lifts)", "8, 18"),
 "RH.LeechLock.riemannHypothesis_of_lock": ("Brandt / Hecke / Ramanujan (definite theta lifts)", "8, 18"),
 "RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels": ("Brandt / Hecke / Ramanujan (definite theta lifts)", "8, 18"),
 "RH.WiringAuto.door_293": ("lattice theta (E8 = the icosian ring, D4, D2)", "8 (theta); icosian layer"),
 "RH.WiringAuto.door_294": ("lattice theta (E8 = the icosian ring, D4, D2)", "8 (theta); icosian layer"),
 "RH.WiringAuto.door_295": ("lattice theta (E8 = the icosian ring, D4, D2)", "8 (theta); icosian layer"),
 "RH.WiringPass.riemannHypothesis_of_d2Lines_explicit": ("lattice theta (E8 = the icosian ring, D4, D2)", "8 (theta); icosian layer"),
 "RH.WiringPass.riemannHypothesis_of_d4Lines_explicit": ("lattice theta (E8 = the icosian ring, D4, D2)", "8 (theta); icosian layer"),
 "RH.WiringPass.riemannHypothesis_of_e8Lines_explicit": ("lattice theta (E8 = the icosian ring, D4, D2)", "8 (theta); icosian layer"),
 "RH.WiringAuto.door_113": ("fold rungs / zero-free abscissa (bootstrap)", "4 (bootstrap), 6"),
 "RH.WiringAuto.door_115": ("fold rungs / zero-free abscissa (bootstrap)", "4 (bootstrap), 6"),
 "RH.WiringAuto.door_9": ("fold rungs / zero-free abscissa (bootstrap)", "4 (bootstrap), 6"),
 "RH.WiringPass.riemannHypothesis_of_completedRung": ("fold rungs / zero-free abscissa (bootstrap)", "4 (bootstrap), 6"),
 "riemannHypothesis_of_collapseRung_two": ("fold rungs / zero-free abscissa (bootstrap)", "4 (bootstrap), 6"),
 "RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic": ("fold rungs / zero-free abscissa (bootstrap)", "4 (bootstrap), 6"),
 "RH.WiringAuto.door_117": ("zero-free region / zero location stated directly", "6, then the bootstrap (4)"),
}
for v in ["107","108","111","119","2","400","405","410","412","418","424","500"]:
    OVERRIDE["RH.WiringAuto.door_" + v] = ("vacuous (hypothesis false as stated)", "-")

rows, fams = [], collections.defaultdict(list)
for d in doors:
    text = d["name"] + "\n" + d["hyps"]
    fam, items = "other", "?"
    for f, rx, it in FAM:
        if re.search(rx, text):
            fam, items = f, it; break
    if not d["hyps"]:
        fam, items = "no hypotheses (rests on open statements)", "-"
    if d["name"] in OVERRIDE:
        fam, items = OVERRIDE[d["name"]]
    fams[fam].append(d["name"])
    rows.append((d["name"], "LIVE" if d["live"] else "", fam, items, re.sub(r"\s+", " ", d["hyps"])[:400]))
with open(sys.argv[2], "w") as f:
    f.write("door\tlive\tfamily\tremark_items\thypotheses(first 400 chars)\n")
    for r in rows: f.write("\t".join(r) + "\n")
for fam, names in sorted(fams.items(), key=lambda x: -len(x[1])):
    print(f"{len(names):4d}  {fam}")
print("\nother:")
for n in fams["other"]: print("  ", n)
