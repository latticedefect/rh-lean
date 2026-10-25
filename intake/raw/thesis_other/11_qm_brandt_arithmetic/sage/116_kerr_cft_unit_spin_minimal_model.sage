# 116_kerr_cft_unit_spin_minimal_model.sage  (2026-09-05)
# The cell's Kerr/CFT charge per unit angular momentum, c_i/J_i = 12/(n_c S) = 4/5 (receipt 115), against:
#   (a) framework numbers: sigma_1/S, 1 - 1/S (Hashimoto weak angle sin^2), N(w) = 4/5 (Ch11 fold element);
#   (b) the unitary minimal model M(p, p+1), c = 1 - 6/(p(p+1)), at p = S = 5;
#   (c) the Z_k parafermion coset SU(2)_k / U(1)_{2k}, c = 2(k-1)/(k+2), at k = n_c = 3;  the k at which 12/(k(k+2)) = 2(k-1)/(k+2);
#   (d) SU(2)_3 quantum dimensions d_j = sin((2j+1)pi/5)/sin(pi/5), the Fibonacci S-matrix, phi = 2 cos(pi/5);
#   (e) the M(5,6) Kac table (conformal weights) and its two modular invariants (A4,A5), (A4,D4) [Cappelli-Itzykson-Zuber];
#   (f) the U(1)_6 theta system = discriminant form (Z/12, x^2/24) of receipt 99: exponents n^2/(4k) at k = 6.
#   (g) Cardy entropy at J_i = 1: 2 pi/sqrt5 nats, in bits.
# Data only.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
n_c, S, sigma1, Z_A = 3, 5, 4, 12
cJ = QQ(12)/(n_c*S)
print("(a) c_i/J_i = 12/(n_c S) =", cJ, "; sigma_1/S =", QQ(sigma1)/S, "; 1 - 1/S =", 1 - QQ(1)/S, "; Z_A/(n_c S) =", QQ(Z_A)/(n_c*S))
rec["a"] = {"c_over_J": str(cJ), "sigma1_over_S": str(QQ(sigma1)/S), "one_minus_1_over_S": str(1 - QQ(1)/S)}
k = var('k')
c_min = lambda p: 1 - QQ(6)/(p*(p+1))
c_pf = lambda kk: QQ(2*(kk-1))/(kk+2)
print("(b) M(p,p+1) central charges p = 3..8:", [(p, c_min(p)) for p in range(3, 9)], "; p = S = 5 gives", c_min(5))
print("(c) Z_k parafermion c = 2(k-1)/(k+2), k = 1..6:", [(kk, c_pf(kk)) for kk in range(1, 7)], "; k = n_c = 3 gives", c_pf(3))
sol_k = solve(12/(k*(k+2)) == 2*(k-1)/(k+2), k)
print("    12/(k(k+2)) = 2(k-1)/(k+2)  <=>  k =", sol_k, "  (k^2 - k - 6 = 0)")
rec["b"] = {str(p): str(c_min(p)) for p in range(3, 9)}; rec["c"] = {str(kk): str(c_pf(kk)) for kk in range(1, 7)}; rec["c_k_solutions"] = [str(x) for x in sol_k]
# (d) SU(2)_3 quantum dimensions and Fibonacci
qd = [ (sin((2*j+1)*pi/5)/sin(pi/5)).simplify_full() for j in [0, 1/2, 1, 3/2] ]
phi = (1 + sqrt(5))/2
print("(d) SU(2)_3 quantum dimensions j = 0, 1/2, 1, 3/2:", qd, "; numeric", [float(x) for x in qd], "; phi = 2cos(pi/5):", bool((2*cos(pi/5) - phi).simplify_full() == 0))
D2 = 1 + phi^2
print("    Fibonacci total quantum dimension D^2 = 1 + phi^2 =", D2.simplify_full(), "= phi*sqrt5:", bool((D2 - phi*sqrt(5)).simplify_full() == 0), "; S-matrix = (1/D) [[1, phi],[phi, -1]]")
rec["d"] = {"quantum_dims": [str(x) for x in qd], "D2": str(D2.simplify_full())}
# (e) Kac table of M(5,6): h_{r,s} = ((6r - 5s)^2 - 1)/120, 1<=r<=4, 1<=s<=5
kac = {}
for r_ in range(1, 5):
    for s_ in range(1, 6):
        kac[(r_, s_)] = QQ((6*r_ - 5*s_)^2 - 1)/120
weights = sorted(set(kac.values()))
print("(e) M(5,6) Kac weights:", weights)
potts = [QQ(0), QQ(2)/5, QQ(7)/5, QQ(3), QQ(1)/15, QQ(2)/3]   # three-state Potts (A4,D4) primaries: 1, eps, X, Y, sigma, Z  (weights)
print("    three-state Potts (A4,D4) primary weights:", potts, "; all in Kac table:", all(w in weights for w in potts))
print("    Fibonacci sector: eps (h = 2/5) fuses eps x eps = 1 + eps; quantum dimension phi; sigma (h=1/15) carries the Z_3")
rec["e"] = {"kac_weights": [str(w) for w in weights], "potts_weights": [str(w) for w in potts]}
# (f) U(1)_6 theta system vs receipt 99's (Z/12, x^2/24)
expo = sorted(set([QQ(n^2)/24 - floor(QQ(n^2)/24) for n in range(12)]))
print("(f) U(1)_6 characters theta_{m,6}: exponents n^2/(4*6) mod 1 over n mod 12:", expo, " (receipt 99: q-values of (Z/12, x^2/24))")
rec["f"] = [str(x) for x in expo]
# (g) Cardy entropy per unit spin
S1 = 2*pi/sqrt(5)
print("(g) S_BH at J_i = 1: 2pi/sqrt5 =", float(S1), "nats =", float(S1/log(2)), "bits  (4 bits = ", float(4*log(2)), "nats; not equal, ratio", float(S1/(4*log(2))), ")")
rec["g"] = {"nats": float(S1), "bits": float(S1/log(2))}
with open(os.path.join(OUT, "116_kerr_cft_unit_spin_minimal_model.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
