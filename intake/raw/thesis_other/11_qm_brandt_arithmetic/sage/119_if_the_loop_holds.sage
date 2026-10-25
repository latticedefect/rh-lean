# 119_if_the_loop_holds.sage  (2026-09-05)
# Consequences forced by the Kerr/CFT loop of Ch4 s4.1.4d (receipts 114-118) if J_i = n_c S = 15 per plane holds.  Data only.
#   (F) the loop closes on (1/sigma_1)*(Z_A/H) = 1/S  <=>  Z_A = n_c sigma_1  (the Ch11 master identity d sigma_1/Z_A = 1)
#   (A) Cardy level: S = 2 pi sqrt(c N/6) with c = 4J/5 and S = 2 pi J/sqrt5  =>  N = 3J/2 = n_c J/2 ; J = 15 -> N = 45/2 (half-integer)
#       S_BH(J=15) = 6 pi sqrt5 nats -> bits ; e^S
#   (C) M(5,6) Kac weights and the three-state Potts weights as framework fractions (S = 5, n_c = 3, b = 7, H = 15)
#   (B) total charge 3 c_i = 36 not in 8Z (no holomorphic VOA, Zhu); 3 * 24 = 72 in 8Z
#   (H) Frolov-Thorne Boltzmann factor per unit angular quantum: e^{-1/T_i} = e^{-2 pi/(3 sqrt5)}
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
S, n_c, b, sigma1, Z_A, H = 5, 3, 7, 4, 12, 15
lhs = QQ(1)/sigma1 * QQ(Z_A)/H
print("(F) (1/sigma_1)(Z_A/H) =", lhs, "; 1/S =", QQ(1)/S, "; equal:", lhs == QQ(1)/S, "; Z_A == n_c*sigma_1:", Z_A == n_c*sigma1, "; Z_A*S == sigma_1*H:", Z_A*S == sigma1*H)
rec["F"] = {"product": str(lhs), "equals_1_over_S": bool(lhs == QQ(1)/S), "Z_A_eq_nc_sigma1": bool(Z_A == n_c*sigma1)}
J = var("J"); N = var("N"); assume(J > 0, N > 0)
sol = solve(2*pi*sqrt((4*J/5)*N/6) == 2*pi*J/sqrt(5), N)
print("(A) Cardy level N with c = 4J/5, S = 2piJ/sqrt5:", sol, "; at J = 15:", [s_.rhs().subs(J=15) for s_ in sol])
S15 = 6*pi*sqrt(5)
print("    S_BH(J=15) = 6 pi sqrt5 =", float(S15), "nats =", float(S15/log(2)), "bits ; e^S =", float(exp(S15)))
rec["A"] = {"N_of_J": [str(s_.rhs()) for s_ in sol], "N_at_15": [str(s_.rhs().subs(J=15)) for s_ in sol], "S_nats": float(S15), "S_bits": float(S15/log(2)), "expS": float(exp(S15))}
kac = sorted(set(QQ((6*r - 5*s)^2 - 1)/120 for r in range(1, 5) for s in range(1, 6)))
potts = [QQ(0), QQ(1)/15, QQ(2)/5, QQ(2)/3, QQ(7)/5, QQ(3)]
names = {QQ(0): "1", QQ(1)/15: "sigma (Z_3-charged)", QQ(2)/5: "epsilon (Fibonacci)", QQ(2)/3: "Z (Z_3-charged)", QQ(7)/5: "psi", QQ(3): "W (spin-3 current)"}
fw = {QQ(0): "0", QQ(1)/15: "1/(n_c S) = 1/H(167)", QQ(2)/5: "2/S", QQ(2)/3: "2/n_c", QQ(7)/5: "b/S", QQ(3): "n_c"}
print("(C) M(5,6) Kac weights:", kac)
for h in potts:
    print("    h = %-5s  %-22s  = %s" % (h, names[h], fw[h]))
print("    M(p,p') = M(S, 2 n_c) = M(5,6): p = S, p' = 2 n_c = |Stab(rho)|")
rec["C"] = {str(h): fw[h] for h in potts}
print("(B) 3 c_i = 36: 36 mod 8 =", 36 % 8, "(holomorphic VOA needs c in 8Z: no) ; 3*24 = 72 mod 8 =", 72 % 8)
rec["B"] = {"36_mod_8": 36 % 8, "72_mod_8": 72 % 8}
bf = exp(-2*pi/(3*sqrt(5)))
print("(H) per-unit spin Boltzmann factor e^{-1/T_i} = e^{-2pi/(3 sqrt5)} =", float(bf), "; 1/T_i =", float(2*pi/(3*sqrt(5))), "; 2 log phi =", float(2*log((1+sqrt(5))/2)), "(not equal)")
rec["H"] = {"factor": float(bf), "inv_T": float(2*pi/(3*sqrt(5)))}
with open(os.path.join(OUT, "119_if_the_loop_holds.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
