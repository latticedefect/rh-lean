# 114_kerr_cft_of_the_cell.sage  (2026-09-05)
# Kerr/CFT for the framework's cell: the extremal Myers-Perry black hole in D = 8 with three equal spins (Ch4 s4.1.2-4.1.4),
# from Lu-Mei-Pope 2008 (arXiv:0811.2225, filed Refs/papers/lmp2008): flat space (l^-1 = 0, Xi_i = 1).
#   even D = 2n, n-1 spins:  X(r) = prod_{k}(r^2 + a_k^2) - 2 M r ;  S_BH = (1/4) A_{D-2} prod_i (r_+^2 + a_i^2) ;
#   J_i = a_i A_{D-2} M / (4 pi) ;  extremal: X(r0) = X'(r0) = 0 ;  X = V (r - r0)^2 + ... ;
#   Frolov-Thorne (4.26, eps = 0):  T_i = V (r0^2 + a_i^2) / (4 pi a_i r0 prod_{j != i} (r0^2 + a_j^2)) ;
#   Cardy (4.28):  S_BH = (pi^2/3) c_i T_i  =>  c_i = 3 S_BH / (pi^2 T_i)   [LMP verify (4.28) explicitly in D = 4..7].
#   odd D = 2n+1, n spins:   X(r) = (1/r^2) prod_k (r^2 + a_k^2) - 2M ;  S_BH = (1/4) A_{D-2} prod_i (r_+^2 + a_i^2)/r_+ ;
#   J_i = a_i A_{D-2} M/(4 pi) ;  T_i = V r0^2 (r0^2 + a_i^2)/(4 pi a_i r0 prod_{j != i}(r0^2 + a_j^2))  (eps = 1).
# Calibration: D = 4 must give c = 12 J (Guica-Hartman-Song-Strominger); D = 5 equal spins against LMP's explicit (3.13).
# Output: for equal spins in D = 4..9, the ratio c_i / J_i, T_i, and r0/a.  Data; the D = 8 Cardy step is LMP's (4.28)
# assumed in the dimension they did not compute explicitly (they verified 4..7).
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
r, a, M = var('r a M'); assume(r > 0, a > 0)
def area_sphere(k):   # volume of the unit S^k
    return 2*pi^((k+1)/2)/gamma((k+1)/2)
print("%3s %6s | %-14s %-22s %-22s %-14s" % ("D", "spins", "r0/a", "T_i", "c_i / J_i", "c_i/J_i (num)"))
for D in range(4, 10):
    if D % 2 == 0:
        n = D//2; ns = n - 1; eps = 0
        X = (r^2 + a^2)^ns - 2*M*r
    else:
        n = (D-1)//2; ns = n; eps = 1
        X = (r^2 + a^2)^ns / r^2 - 2*M
    # extremal: solve X = 0 and X' = 0 for (M, r0) with a fixed
    sols = solve([X == 0, diff(X, r) == 0], [M, r], solution_dict=True)
    sol = [s_ for s_ in sols if bool(s_[r] > 0) and s_[r].imag() == 0][0]
    r0 = sol[r]; M0 = sol[M]
    V = (diff(X, r, 2)/2).subs({r: r0, M: M0}).simplify_full()
    A = area_sphere(D-2)
    if eps == 0:
        S = A/4 * (r0^2 + a^2)^ns
    else:
        S = A/4 * (r0^2 + a^2)^ns / r0
    J = a*A*M0/(4*pi)
    T = (V * r0^(2*eps) * (r0^2 + a^2) / (4*pi*a*r0*(r0^2 + a^2)^(ns-1))).simplify_full()
    c = (3*S/(pi^2*T)).simplify_full()
    ratio = (c/J).simplify_full()
    print("%3d %6d | %-14s %-22s %-22s %-14.6f" % (D, ns, (r0/a).simplify_full(), T, ratio, float(ratio)))
    rec[D] = {"spins": ns, "r0_over_a": str((r0/a).simplify_full()), "T_i": str(T), "c_over_J": str(ratio), "c_over_J_num": float(ratio), "S": str(S.simplify_full()), "J": str(J.simplify_full())}
# calibration D = 5 against LMP (3.13) with a = b, l^-1 = 0: c = 6 pi a (r0^2 + b^2)^2 / (r0^2 V), V = 4, and their J = pi M a/2
r0_5 = a  # from LMP (3.4): ab = r0^2 at l^-1 = 0 with a = b
c_lmp = 6*pi*a*(r0_5^2 + a^2)^2/(r0_5^2*4)
M_5 = (r0_5^2 + a^2)^2*(r0_5^2 + a^2)^2/(2*r0_5^4*(2*r0_5^2 + 2*a^2))
J_lmp = pi*M_5*a/2
print("\ncalibration D = 5 (LMP eq. 3.13 explicit, a = b): c/J =", (c_lmp/J_lmp).simplify_full(), " ; our table row D=5 gives", rec[5]["c_over_J"])
print("calibration D = 4: c/J =", rec[4]["c_over_J"], " (GHSS: 12)")
print("\nthe cell, D = 8, three equal spins: r0/a =", rec[8]["r0_over_a"], "; c_i/J_i =", rec[8]["c_over_J"], "; T_i =", rec[8]["T_i"])
print("  J_i needed for c_i = 12 = Z_A:", 12/QQ(rec[8]["c_over_J_num"]) if rec[8]["c_over_J_num"] else None, "; J_i needed for c_i = 36:", 36/QQ(rec[8]["c_over_J_num"]))
rec["cell_D8_J_for_c12"] = str(12/QQ(rec[8]["c_over_J_num"]))
with open(os.path.join(OUT, "114_kerr_cft_of_the_cell.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
