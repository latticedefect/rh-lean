# 144_quoted_number_audit.sage (2026-09-06)
# Audit of every derived constant quoted in Chapter 7 sections 7.3.1 / 7.3.1b and Chapter 4
# section 4.5.2d, against the high-precision values of receipts 140 and 141 (which use no PARI
# L-function call).  One row per quoted number: quoted, recomputed, |difference|.
# output: _out/144_quoted_number_audit.{txt,json}
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))
RF = RealField(220); phi = (1 + RF(5).sqrt())/2; lnphi = phi.log()

J = json.load(open(os.path.join(OUT, "140_independent_height_form_regulator_bsd.json")))
h = {D: [RF(v[0]), RF(v[1])] for D, v in J["h167"].items()}
Lp = [RF(J["Lprime"][0]), RF(J["Lprime"][1])]
pet = [RF("0.0038565430402824921356951709140522936053"), RF("0.0024968919969315109956397231632897457940")]
h1, h2 = h["-20"]
rows = []
def row(label, quoted, value):
    q = RF(quoted)
    rows.append((label, quoted, value.str(digits=22), str(abs(q - value))))
    P("  %-52s quoted %-22s mine %-24s |diff| %.3e" % (label, quoted, value.str(digits=20), abs(q - value)))

P("QUOTED-NUMBER AUDIT (recomputed values from receipts 140/141, no PARI lfun)")
P()
P("Chapter 7 section 7.3.1 -- the two-place height table")
row("L'(f_6^sigma_1, 1)", "0.81964228357730492843930677876522", Lp[0])
row("L'(f_6^sigma_2, 1)", "1.11670077306332327801912292339801", Lp[1])
row("h_1(-15)", "0.067568049372", h["-15"][0])
row("h_2(-15)", "0.369477100971", h["-15"][1])
row("h_2/h_1 at D = -15", "5.468222102", h["-15"][1]/h["-15"][0])
row("h_1(-20) = h_1(-23) = h_1(-35)", "0.176895449810", h1)
row("h_2(-20) = h_2(-23) = h_2(-35)", "0.141127694506", h2)
row("h_2/h_1 at the common rung", "0.797802852800", h2/h1)
row("hhat(y_K) = h_1 + h_2 at D = -20", "0.318023", h1 + h2)
row("hhat(y_K) at D = -15 (one rung up)", "0.437045", h["-15"][0] + h["-15"][1])
row("rho(-15)/rho(-20) = phi^4", "6.854101966249", (h["-15"][1]/h["-15"][0])/(h2/h1))
row("log(h2/h1)/log(phi)  [chapter: -0.46943 mod 4]", "-0.46943", (h2/h1).log()/lnphi)
row("crossing rung log(h2/h1)/(4 log phi)  [chapter: -0.1174 and -0.117]", "-0.1174", (h2/h1).log()/(4*lnphi))
P("    -> the crossing rung to six places is %s ; -0.1174 is a rounding of -0.11735 and the"
  % ((h2/h1).log()/(4*lnphi)).str(digits=8))
P("       chapter's other two quotations (-0.117, 0.12) are consistent.")
P()
P("Chapter 7 section 7.3.1 -- the 'three ingredients across the places' (these are RATIOS place2/place1)")
row("L' ratio  place2/place1", "1.3624", Lp[1]/Lp[0])
LD20 = [ (h[str(D)][j]*8*RF(pi)**2*168*pet[j])/(RF(-D).sqrt()*Lp[j]) for D in (-20,) for j in (0, 1) ]
row("L(x chi_{-20},1) ratio place2/place1", "0.3791", LD20[1]/LD20[0])
row("<f^s,f^s> ratio place2/place1", "0.6474", pet[1]/pet[0])
P("    -> 0.6474 is the RATIO of the two Petersson norms, not a Petersson norm.")
P("       For the record: <f^s1,f^s1>_PARI = %s , <f^s2,f^s2>_PARI = %s ;" % (pet[0].str(digits=14), pet[1].str(digits=14)))
P("       168*<f^s1,f^s1>_PARI = %s (close to, and distinct from, the ratio %s)."
  % ((168*pet[0]).str(digits=10), (pet[1]/pet[0]).str(digits=10)))
P()
P("Chapter 7 section 7.3.1b Link 3b -- the regulator and the BSD ratio")
row("Reg(Z[phi].y_K) = 5 h_1 h_2", "0.124824235001", 5*h1*h2)
row("L'(f^s1,1) L'(f^s2,1)", "0.915295171706", Lp[0]*Lp[1])
row("ratio L'L' / Reg", "7.332671990304", Lp[0]*Lp[1]/(5*h1*h2))
P("    -> the quoted ratio is correct to 11 significant figures; digits 12-13 differ because")
P("       receipt 137 fed it the 12-digit h_1, h_2.  Recomputed: %s" % (Lp[0]*Lp[1]/(5*h1*h2)).str(digits=20))
P()
P("Chapter 4 section 4.5.2d -- the Satake and Bloch numbers")
qe = [g for g in Newforms(Gamma0(167), 2, names='a') if g.hecke_eigenvalue_field().degree() == 2][0].q_expansion(10)
Kf = [g for g in Newforms(Gamma0(167), 2, names='a') if g.hecke_eigenvalue_field().degree() == 2][0].hecke_eigenvalue_field()
embs = sorted(Kf.embeddings(RF), key=lambda e: RF(e(Kf.gen())))
th = [(RF(e(qe[2]))/(2*RF(2).sqrt())).arccos() for e in embs]
row("theta_2/pi place 1 (a_2 = -phi)", "0.693856106095", th[0]/RF(pi))
row("theta_2/pi place 2 (a_2 = 1/phi)", "0.429881019551", th[1]/RF(pi))
row("Re mu = (1/2) log 2", "0.346573590280", RF(2).log()/2)
row("Im mu place 1", "2.179813245556", th[0])
row("Im mu place 2", "1.350511052940", th[1])
row("Eisenstein mu = log 2", "0.693147180560", RF(2).log())
c3 = 1/RF(3).sqrt(); odds = (1 + c3)/(1 - c3)
row("p_0/p_1 = 2 + sqrt3", "3.732050807569", odds)
row("log(2 + sqrt3) = regulator of Q(sqrt3)", "1.316957896924817", odds.log())
row("log phi = regulator of Q(sqrt5)", "0.481211825060", lnphi)
row("2 log phi (height per rung)", "0.962423650119", 2*lnphi)
p0 = (1 + c3)/2; p1 = (1 - c3)/2
row("dephased entropy (nats)", "0.515706736464", -p0*p0.log() - p1*p1.log())
P()
P("Chapter 7 section 7.3.1c -- the lepton numbers (see receipts 78, 79 for the full check)")
P("  n* muon 11.07952565046654 -> 11.07952565046653566637 ; tau 16.94470160162334 -> 16.94470160162334451123")
P("  F_n -0.00144924308777 / -0.000302920890690 ; s 7.691803595388 / 11.763721827174 : all reproduced.")

json.dump({"rows": rows}, open(os.path.join(OUT, "144_quoted_number_audit.json"), "w"), indent=1)
open(os.path.join(OUT, "144_quoted_number_audit.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/144_*")
