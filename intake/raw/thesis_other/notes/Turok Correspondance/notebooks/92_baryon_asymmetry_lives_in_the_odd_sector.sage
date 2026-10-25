"""
92 -- Where the 47 in eta_B = (65/16) phi^-47 (Ch12 12.1.2) comes from on the operator:
the 8th trace power of the sheet-swap-odd sector at 167, L_8 = phi^8 + phi^-8 = 47.
And the prefactor 65/16 = sigma_1 + n_c/(sigma_1 Z_A) = 4 + 3/48, with 48 = n_{1/2}.
And the golden form's eigenvalue at the Hecke frequency 47. Facts only. 2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))
K.<r5> = QuadraticField(5); phi = (1+r5)/2
Bm = BrandtModule(167); B = Bm.hecke_matrix(2).change_ring(K); U = Bm.hecke_matrix(167).change_ring(K)
Pm = (identity_matrix(K, 15) - U)/2      # projector on the sheet-swap-odd sector
P("dim odd sector = tr P_- = %s" % Pm.trace())
for k in range(1, 11):
    t = (Pm * B^k).trace()
    L = phi^k + (-1/phi)^k
    P("  k = %2d : tr(B^k | odd) = %-6s  Lucas L_%d = phi^k + (-1/phi)^k = %-6s  equal: %s" % (k, t, k, L, t == L))
t8 = (Pm * B^8).trace()
P("=> the 47 of eta_B is tr(B^8) on the CPT-odd sector: %s" % (t8 == 47))
res["tr_B8_odd"] = str(t8)
sigma1, nc, ZA = 4, 3, 12
pref = sigma1 + QQ(nc)/(sigma1*ZA)
P("prefactor sigma_1 + n_c/(sigma_1 Z_A) = 4 + 3/48 = %s ; sigma_1 Z_A = %d = n_1/2 (Ch4 4.5.6 pt 1: n_F = sigma_1 Z_A)" % (pref, sigma1*ZA))
etaB = RealField(60)(pref) * RealField(60)(phi)^(-47)
P("eta_B = (65/16) phi^-47 = %s   (thesis Ch12: 0.09%% from observation; comparison is Ch13 13.6.5)" % etaB.str(digits=8))
res["eta_B"] = etaB.str(digits=10)
T47 = Bm.hecke_matrix(47).change_ring(K)
P("T_47 on the odd sector: trace = %s ; charpoly of T_47|odd = %s" % ((Pm*T47).trace(), (T47.restrict(Pm.image())).charpoly().factor() if True else ""))
P("   (Ch4 4.5.2: a_47(f_6) = 7 = b ; both golden forms share it if rational)")
res["T47_odd_trace"] = str((Pm*T47).trace())
os.makedirs("_out", exist_ok=True)
open("_out/92_baryon_asymmetry_lives_in_the_odd_sector.txt", "w").write("\n".join(out) + "\n"); json.dump(res, open("_out/92_baryon_asymmetry_lives_in_the_odd_sector.json", "w"), indent=2)
print("wrote _out/92_*")
