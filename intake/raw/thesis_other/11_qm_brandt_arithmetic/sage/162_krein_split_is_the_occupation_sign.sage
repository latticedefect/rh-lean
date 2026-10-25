# 162_krein_split_is_the_occupation_sign.sage  (2026-09-06)
# Chapter 11 section 11.2.5's Krein form [x,y] = <x, S y> on S = D^{-1/2} B D^{1/2} (receipt 22), against the
# sign structure of the fermionic determinant det(I - uB) = prod (1 - u lambda_a) and of the Hartnoll-Yang
# charged-pair occupation N_a = (lambda_a t - 4 t^2)/(1 - lambda_a t + 2 t^2) of receipt 77 / Ch7 7.3.1c,
# on the lepton domain u < 1/3.  Levels 167, 263, 349.
#   (1) Krein inertia (n_+, n_-) of the energy form, per level;
#   (2) sign of every factor (1 - u lambda_a) on u < 1/3;
#   (3) sign of d/du (1 - u lambda_a) = -lambda_a : the Krein split;
#   (4) sign of the HY occupation N_a at the actual lepton roots t*, per level, compared with (3);
#   (5) the split of Z_p - H = sum_a lambda_a/(x - lambda_a) into Krein-positive and Krein-negative parts;
#   (6) section 11.2.5's numbers at 167: tr J, the orbit-a straddle, the photon norm.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))
R = RealField(220)
me = R("0.51099895069")
LEVELS = {167: None, 263: R("105.6583755")/me, 349: R("1776.86")/me}
NSTAR = {263: R("11.079525650466535666371049665251208843166737521840241308524599727"),
         349: R("16.944701601623344511232818051510142509144270060853658600838028616")}
phi = (1 + R(5).sqrt())/2
rec = {"date": "2026-09-06", "levels": {}}

for p in (167, 263, 349):
    Bm = BrandtModule(p); B = Bm.hecke_matrix(2); H = B.nrows()
    # weight-symmetrised S: Eichler B_ij w_j = w_i B_ji with w the Brandt monodromy weights,
    # so A = B*diag(w) is symmetric and S = diag(w)^{-1/2} B diag(w)^{1/2} is symmetric.
    wts = list(Bm.monodromy_weights())
    Dw = diagonal_matrix(QQ, wts)
    eichler = ((B*Dw) == (B*Dw).transpose())
    Dh = diagonal_matrix(R, [R(x).sqrt() for x in wts])
    S = Dh.inverse()*matrix(R, B)*Dh
    sym_err = max(abs(S[i,j] - S[j,i]) for i in range(H) for j in range(H))
    ev_S = sorted([R(e) for e in matrix(RDF, S).eigenvalues()], reverse=True)
    npos = sum(1 for e in ev_S if e > 0); nneg = sum(1 for e in ev_S if e < 0); nzero = H - npos - nneg
    P("=== level %d : H = %d ===" % (p, H))
    P("  (1) Brandt weights w = %s ; B*diag(w) symmetric: %s ; |S - S^T|_max = %.2e" % (wts, eichler, sym_err))
    P("      Krein inertia (n_+, n_-, n_0) = (%d, %d, %d) ; index = %d" % (npos, nneg, nzero, npos - nneg))
    evs = sorted([R(e) for e in matrix(RDF, B).eigenvalues()], reverse=True)
    P("      spectrum of B and of S agree to %.2e" % max(abs(a - b) for a, b in zip(evs, ev_S)))
    # (2) sign of the factors on the lepton domain
    xs = [R(4), R(10), R(100), R(3477)]
    P("  (2) sign of (1 - lambda_a/x) for x > 3 (u < 1/3):")
    for x in xs:
        neg = sum(1 for lam in evs if 1 - lam/x <= 0)
        P("      x = %-8s factors <= 0 : %d of %d ; det(I - uB) = %.12e" % (x, neg, H, prod(1 - lam/x for lam in evs)))
    # (3) Krein split = sign of lambda
    kpos = [lam for lam in evs if lam > 0]; kneg = [lam for lam in evs if lam < 0]
    P("  (3) sign(lambda_a): positive %d, negative %d  (Krein-positive / Krein-negative)" % (len(kpos), len(kneg)))
    # (4) HY occupation sign at the lepton root
    row = {"H": int(H), "inertia": [int(npos), int(nneg), int(nzero)],
           "n_lambda_pos": int(len(kpos)), "n_lambda_neg": int(len(kneg))}
    if p in NSTAR:
        n_star = NSTAR[p]; x = phi^n_star; t = 2/(x + (x^2 - 8).sqrt())
        occ = []
        for lam in evs:
            Da = 1 - lam*t + 2*t^2
            Na = (lam*t - 4*t^2)/Da
            occ.append(Na)
        opos = sum(1 for N in occ if N > 0); oneg = sum(1 for N in occ if N < 0)
        match = all((N > 0) == (lam > 0) for N, lam in zip(occ, evs))
        P("  (4) at the lepton root n* = %.15f : x = %.10f, t = 2^{-s} = %.12e, 4t = %.12e"
          % (n_star, x, t, 4*t))
        P("      occupations N_a > 0 : %d ; N_a < 0 : %d ; sign(N_a) == sign(lambda_a) for all a : %s"
          % (opos, oneg, match))
        P("      smallest positive lambda = %.12f  vs 4t = %.12e  (the only way the two splits differ)"
          % (min([l for l in evs if l > 0]), 4*t))
        P("      sum_a N_a = %.15f ; Z_p - H = %.15f"
          % (sum(occ), sum(lam/(x - lam) for lam in evs)))
        # (5) split of Z_p - H
        zpos = sum(lam/(x - lam) for lam in kpos); zneg = sum(lam/(x - lam) for lam in kneg)
        P("  (5) Z_p - H = %.15f = (Krein +) %.15f + (Krein -) %.15f  ; ratio = %.12f"
          % (zpos + zneg, zpos, zneg, -zpos/zneg))
        row.update({"n_star": str(n_star), "x": str(x.n(digits=18)), "t": str(t.n(digits=18)),
                    "occ_pos": int(opos), "occ_neg": int(oneg), "occ_sign_matches_krein": bool(match),
                    "Z_minus_H": str((zpos + zneg).n(digits=18)),
                    "Z_krein_pos": str(zpos.n(digits=18)), "Z_krein_neg": str(zneg.n(digits=18))})
    rec["levels"][str(p)] = row
    P("")

# ---------- (6) section 11.2.5's numbers at 167
P("(6) SECTION 11.2.5 AT 167")
Bm = BrandtModule(167); B = Bm.hecke_matrix(2); H = 15
wts = list(Bm.monodromy_weights())
Dh = diagonal_matrix(R, [R(x).sqrt() for x in wts])
S = Dh.inverse()*matrix(R, B)*Dh
P("  Brandt weights at 167: %s ; |S - S^T|_max = %.2e" % (wts, max(abs(S[i,j]-S[j,i]) for i in range(H) for j in range(H))))
Sm = matrix(RDF, S)
evals, evecs = Sm.eigenmatrix_right()
lam_list = [R(evals[i,i]) for i in range(H)]
P("  eigenvalues of S sorted: %s" % [float(l) for l in sorted(lam_list, reverse=True)])
P("  tr J = n_+ - n_- = %d" % (sum(1 for l in lam_list if l > 0) - sum(1 for l in lam_list if l < 0)))
for target, nm in ((R(1)/phi, "orbit-a 1/phi"), (-phi, "orbit-a -phi"), (R(3), "photon")):
    i = min(range(H), key=lambda k: abs(lam_list[k] - target))
    v = vector(R, [R(evecs[r, i]) for r in range(H)]); v = v/v.norm()
    krein = v*(S*v)
    P("  %-16s lambda = %14.12f  Krein norm [v,v] = <v, S v> = %+.15f  (= lambda for a unit vector)"
      % (nm, lam_list[i], krein))
rec["s11_2_5"] = {"tr_J": int(sum(1 for l in lam_list if l > 0) - sum(1 for l in lam_list if l < 0))}
open(os.path.join(OUT, "162_krein_split_is_the_occupation_sign.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "162_krein_split_is_the_occupation_sign.json"), "w"), indent=1, default=str)
print("wrote _out/162_*")
