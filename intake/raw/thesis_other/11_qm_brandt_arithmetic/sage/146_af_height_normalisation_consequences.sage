# 146_af_height_normalisation_consequences.sage (2026-09-06)
# Consequences for the golden surface of the modular-degree law established in receipt 145.
# (1) The intrinsic form of the law, checked numerically on the elliptic curves of receipt 145:
#     with h^{104} := sqrt|D| L'(f,1) L(f x chi_D, 1) / (8 pi^2 [Gamma(1):Gamma_0(N)] <f,f>_PARI),
#         hhat_E(y_K) = (modular_degree / 2) * h^{104},   equivalently   h^{104} = 2 hhat_E / deg(phi).
#     The quantity h^{104}/2 = hhat_E/deg(phi) is intrinsic to J_0(N): it is the theta-height of the
#     f-isotypic projection c_f = e_f . c_K of the Heegner class, because e_f = (1/deg) pi^dual pi
#     and <pi^dual P, pi^dual P>_J = deg . hhat_E(P).  Checked here curve by curve.
# (2) The modular kernel of A_f = 167a: Sage's modular_degree and the order/invariants of the kernel,
#     against Chapter 5 section 5.3.3's "(Z/2)^4, order 16, modular degree 4".
# (3) The table of alternatives for the absolute heights of receipt 104 and the resulting
#     BSD ratio L'L'/Reg under each, with the numbers.
# output: _out/146_af_height_normalisation_consequences.{txt,json}
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))
RF = RealField(220); PI = RF(pi)

# ---------------- (1) the intrinsic form on elliptic curves -----------------------------------
P("(1) THE INTRINSIC FORM OF THE MODULAR-DEGREE LAW, ON THE CURVES OF RECEIPT 145")
J145 = json.load(open(os.path.join(OUT, "145_gross_zagier_modular_degree_factor.json")))["rows"]
P("  for each row: h^{104} = 2 hhat_E / deg ; and h^{104}/2 = hhat_E/deg = the theta-height of c_f in J_0(N)")
P("  %-7s %5s %6s %20s %20s %20s %14s" % ("curve", "deg", "D", "hhat_E(y_K)", "h^{104}", "hhat_E/deg", "R (=1?)"))
ok = 0; tot = 0
for r in J145:
    hh = RF(r["hhat"]); d = ZZ(r["deg"]); gz_free = RF(r["gz_free"])
    if gz_free == 0: continue
    h104 = 2*hh/d
    tot += 1
    ok += int(abs(RF(r["R"]) - 1) < RF(1e-10))
    P("  %-7s %5d %6d %20.15f %20.15f %20.15f %14.10f" % (r["curve"], d, r["D"], hh, h104, hh/d, RF(r["R"])))
P("  rows with R = 1 to 1e-10: %d of %d" % (ok, tot))
P()

# ---------------- (2) the modular kernel of A_f ------------------------------------------------
P("(2) THE MODULAR KERNEL OF A_f = 167a")
J = J0(167)
A = [X for X in J.decomposition() if X.dimension() == 2][0]
B = A.complement()
mk = A.modular_kernel()
P("  A_f = %s ; dimension %d" % (A, A.dimension()))
P("  Sage modular_degree(A_f) = %s   (defined as sqrt of the degree of the modular kernel)" % A.modular_degree())
P("  modular kernel: %s ; order = %s ; invariants = %s" % (mk, mk.order(), mk.invariants()))
inter = A.intersection(B)
P("  A_f intersect its complement B: %s ; order = %s" % (inter, [g.order() if hasattr(g, 'order') else g for g in [inter]]))
try:
    P("    invariants = %s" % inter[0].invariants())
except Exception:
    try:
        P("    invariants = %s" % inter.invariants())
    except Exception as ex:
        P("    (invariants not directly available: %s)" % str(ex)[:80])
P("  Chapter 5 section 5.3.3 records: A cap B has invariants (Z/2)^4, order 16, modular degree 4.")
P("  elliptic control: 37a1 modular_degree %s, kernel order %s ; 197a1 modular_degree %s"
  % (EllipticCurve('37a1').modular_degree(),
     [X for X in J0(37).decomposition() if X.dimension() == 1][0].modular_kernel().order(),
     EllipticCurve('197a1').modular_degree()))
P()

# ---------------- (3) the alternatives and their numbers ---------------------------------------
P("(3) THE ALTERNATIVES FOR THE ABSOLUTE HEIGHTS AT LEVEL 167, AND THE BSD RATIO UNDER EACH")
J140 = json.load(open(os.path.join(OUT, "140_independent_height_form_regulator_bsd.json")))
h1 = RF(J140["h167"]["-20"][0]); h2 = RF(J140["h167"]["-20"][1])
LpLp = RF(J140["LpLp"])
P("  receipt 104/140 values (the h^{104} normalisation, kappa = 1):")
P("    h_1 = %s ; h_2 = %s ; hhat = %s ; Reg = 5 h_1 h_2 = %s ; L'L'/Reg = %s"
  % (h1.str(digits=18), h2.str(digits=18), (h1 + h2).str(digits=18), (5*h1*h2).str(digits=18),
     (LpLp/(5*h1*h2)).str(digits=18)))
P()
P("  %-46s %14s %14s %14s %16s %16s" % ("normalisation", "factor m", "h_1", "h_2", "Reg = 5 h1 h2", "L'L'/Reg"))
alts = [("receipt 104 as it stands (kappa = 1)", QQ(1)),
        ("theta-height of c_f in J_0(167) (h^{104}/2)", QQ(1)/2),
        ("elliptic law transported by modular_degree 4: m = 4/2", QQ(2)),
        ("if the transport factor were 1/4", QQ(1)/4),
        ("if the transport factor were 4", QQ(4))]
tab = []
for lab, m in alts:
    H1 = RF(m)*h1; H2 = RF(m)*h2; Rg = 5*H1*H2
    tab.append({"label": lab, "m": str(m), "h1": H1.str(digits=18), "h2": H2.str(digits=18),
                "Reg": Rg.str(digits=18), "ratio": (LpLp/Rg).str(digits=18)})
    P("  %-46s %14s %14.12f %14.12f %16.12f %16.12f" % (lab, m, H1, H2, Rg, LpLp/Rg))
P()
P("  every RATIO is invariant under m: h_2/h_1 = %s in every row; and each cross-D ratio"
  % (h2/h1).str(digits=18))
P("    sqrt(h_i(D)/h_i(D')) is a ratio of two numbers carrying the same m, so the rung table,")
P("    the phi^{+-2} pattern, the sqrt5 and 2 multipliers and the Kohnen-Zagier check are untouched.")
P("  the BSD statement scales as ratio -> ratio / m^2 : with |A_f(Q)_tors| = 1 and c_167 = 1,")
P("    Omega_{A_f} |Sha| / index^2 = L'L'/Reg in the chosen normalisation.")

json.dump({"alternatives": tab, "elliptic_rows_R1": int(ok), "elliptic_rows": int(tot),
           "modular_degree_Af": int(A.modular_degree()), "modular_kernel_order": int(mk.order())},
          open(os.path.join(OUT, "146_af_height_normalisation_consequences.json"), "w"), indent=1)
open(os.path.join(OUT, "146_af_height_normalisation_consequences.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/146_*")
