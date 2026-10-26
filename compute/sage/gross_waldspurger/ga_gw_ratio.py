# ga_gw_ratio.py -- part (a): combine the exact Brandt weights (ga_exact_<p>.json) with the central values (ga_lvals_<p>.json).
# R_eta(f) = w_f(P_eta) * L(Sym^2 f, 2) / L(f x rho, 1)         (GW for the cubic ring class character; predicted constant)
# R_1(f)   = w_f(x1) * L(Sym^2 f, 2) / (L(f,1) L(f x chi_-3, 1)) (Gross for D = -3; predicted constant on eps = +1, w = 0 on eps = -1)
# Usage: python3 ga_gw_ratio.py p
import json, sys, math
p = int(sys.argv[1])
ex = json.load(open("ga_exact_%d.json" % p))
import os, re
if os.path.exists("ga_lvals_%d.json" % p):
    lv = json.load(open("ga_lvals_%d.json" % p))
else:   # the run's json dump failed (Sage Integer in the header); every value is printed in the log to 12 digits
    forms = []
    for line in open("ga_lvals_%d.log" % p):
        mm = re.search(r"emb (\d+): a2 ([-+\d.]+) a_p ([-+\d]+) \| L\(f x rho,1\) (\S+) \(feq (\S+)\) \| L\(Sym2,2\) (\S+) \(feq (\S+)\) \| L\(f,1\) (\S+) \(feq (\S+)\) \| L\(f x chi3,1\) (\S+) eps ([-+\d]+) \(feq (\S+)\)", line)
        if mm:
            g = mm.groups()
            forms.append(dict(a2=float(g[1]), a3=None, a5=None, a_p=int(g[2]), L_f_rho_1=float(g[3]), feq_f_rho=float(g[4]), L_sym2_2=float(g[5]),
                              feq_sym2=float(g[6]), L_f_1=float(g[7]), feq_f=float(g[8]), L_f_chi3_1=float(g[9]), eps_f_chi3=int(g[10]), feq_f_chi3=float(g[11])))
    lv = dict(forms=forms, source="parsed from log")
emb = []
for o in ex["orbits"]:
    if o["eisenstein"]: continue
    for e in o["embeddings"]: emb.append(dict(e, W=o["W"], dim=o["dim"]))
rows = []
for f in lv["forms"]:
    m = min(emb, key=lambda e: abs(e["a2"] - f["a2"]))
    dist = abs(m["a2"] - f["a2"])
    Reta = m["w_eta"] * f["L_sym2_2"] / f["L_f_rho_1"]
    prod = f["L_f_1"] * f["L_f_chi3_1"]
    R1 = m["w_x1"] * f["L_sym2_2"] / prod if abs(prod) > 1e-8 else None
    rows.append(dict(dim=m["dim"], W=m["W"], a_p=f["a_p"], a2=f["a2"], match_dist=dist, w_eta=m["w_eta"], w_x1=m["w_x1"], w_P0=m["w_P0"],
                     L_f_rho=f["L_f_rho_1"], L_sym2=f["L_sym2_2"], Lf1=f["L_f_1"], Lfchi=f["L_f_chi3_1"], R_eta=Reta, R_1=R1,
                     feq=max(f["feq_f_rho"], f["feq_sym2"], f["feq_f"], f["feq_f_chi3"])))
for r in rows:
    print("dim %2d W %+d a_p %+d a2 %+.6f | w_eta %.8f L(f x rho,1) %.10f L(Sym2,2) %.10f R_eta %.9f | w_x1 %.3e L(f,1)L(fxchi,1) %.3e R_1 %s | worst feq %.0f match %.1e" % (
        r["dim"], r["W"], r["a_p"], r["a2"], r["w_eta"], r["L_f_rho"], r["L_sym2"], r["R_eta"], r["w_x1"], r["Lf1"] * r["Lfchi"],
        "%.9f" % r["R_1"] if r["R_1"] is not None else "-", r["feq"], r["match_dist"]))
Re = [r["R_eta"] for r in rows]; R1 = [r["R_1"] for r in rows if r["R_1"] is not None]
def spread(v): m = sum(v) / len(v); return m, (max(v) - min(v)) / abs(m)
print("R_eta: mean %.10f, relative spread (max-min)/mean %.2e over %d forms" % (*spread(Re), len(Re)))
if R1: print("R_1 (eps=+1): mean %.10f, relative spread %.2e over %d forms" % (*spread(R1), len(R1)))
print("eps = -1 forms: w_x1 =", [r["w_x1"] for r in rows if r["W"] == -1], " w_eta =", [round(r["w_eta"], 8) for r in rows if r["W"] == -1])
print("L(f x rho, 1) > 0 for all f:", all(r["L_f_rho"] > 0 for r in rows), "; ratio R_eta / R_1 (mean):", (sum(Re) / len(Re)) / (sum(R1) / len(R1)) if R1 else None)
json.dump(dict(p=p, rows=rows, R_eta_mean_spread=spread(Re), R_1_mean_spread=spread(R1) if R1 else None), open("ga_gw_ratio_%d.json" % p, "w"), indent=1)
