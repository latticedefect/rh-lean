# 115_kerr_cft_closed_forms.sage  (2026-09-05)
# Closed forms for the equal-spin extremal flat Myers-Perry black hole in every dimension d >= 4 (both parities), from the
# Lu-Mei-Pope 2008 expressions used in receipt 114 (X(r), S_BH, J_i, Frolov-Thorne T_i, Cardy c_i = 3 S/(pi^2 T_i)).
# Candidate identities (n_s = number of equal spins; r0 = extremal horizon radius; a = spin parameter):
#   (1)  S_BH = 2 pi J_i (r0/a)                   (2)  2 pi T_i = n_s (a/r0)                (3)  c_i = 12 J_i (r0/a)^2 / n_s
#   (4)  (r0/a)^2 = 1/(d-3) (even d),  2/(d-3) (odd d)
# For the cell d = 8: (r0/a)^2 = 1/5, c_i = 12 J_i/(3*5) = Z_A J_i/(n_c S), 2 pi T_i = 3 sqrt5, S_BH = 2 pi J_i/sqrt5.
# Each identity is checked EXACTLY (symbolic difference == 0) for d = 4..16.  Data only.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
r, a, M = var('r a M'); assume(r > 0, a > 0)
def area_sphere(k): return 2*pi^((k+1)/2)/gamma((k+1)/2)
print("%3s %3s | %-12s %-16s %-14s %-14s | (1) (2) (3) (4)" % ("d", "n_s", "(r0/a)^2", "2pi T_i", "c_i/J_i", "S/J_i"))
for D in range(4, 17):
    if D % 2 == 0:
        ns = D//2 - 1; eps = 0; X = (r^2 + a^2)^ns - 2*M*r
    else:
        ns = (D-1)//2; eps = 1; X = (r^2 + a^2)^ns / r^2 - 2*M
    sols = solve([X == 0, diff(X, r) == 0], [M, r], solution_dict=True)
    sol = [s_ for s_ in sols if bool(s_[r] > 0) and s_[r].imag() == 0][0]
    r0 = sol[r]; M0 = sol[M]
    V = (diff(X, r, 2)/2).subs({r: r0, M: M0}).simplify_full()
    A = area_sphere(D-2)
    S = A/4 * (r0^2 + a^2)^ns / r0^eps
    J = a*A*M0/(4*pi)
    T = (V * r0^(2*eps) * (r0^2 + a^2) / (4*pi*a*r0*(r0^2 + a^2)^(ns-1))).simplify_full()
    c = (3*S/(pi^2*T)).simplify_full()
    q = ((r0/a)^2).simplify_full()
    chk1 = bool((S - 2*pi*J*(r0/a)).simplify_full() == 0)
    chk2 = bool((2*pi*T - ns*(a/r0)).simplify_full() == 0)
    chk3 = bool((c - 12*J*(r0/a)^2/ns).simplify_full() == 0)
    chk4 = bool(q == (1/(D-3) if D % 2 == 0 else 2/(D-3)))
    print("%3d %3d | %-12s %-16s %-14s %-14s | %s %s %s %s" % (D, ns, q, (2*pi*T).simplify_full(), (c/J).simplify_full(), (S/J).simplify_full(), chk1, chk2, chk3, chk4))
    rec[D] = {"n_s": ns, "r0_over_a_sq": str(q), "two_pi_T": str((2*pi*T).simplify_full()), "c_over_J": str((c/J).simplify_full()),
              "S_over_J": str((S/J).simplify_full()), "id1": chk1, "id2": chk2, "id3": chk3, "id4": chk4}
print("\ncell d = 8: c_i/J_i =", rec[8]["c_over_J"], "= 12/(3*5);  2 pi T_i =", rec[8]["two_pi_T"], ";  S/J_i =", rec[8]["S_over_J"])
print("J_i with c_i = 12:", 15, ";  S_BH at J_i = 15:", (2*pi*15/sqrt(5)).simplify_full(), "=", float(2*pi*15/sqrt(5)))
rec["all_identities_hold_d4_16"] = all(rec[D][k] for D in range(4, 17) for k in ("id1", "id2", "id3", "id4"))
print("all four identities exact for d = 4..16:", rec["all_identities_hold_d4_16"])
with open(os.path.join(OUT, "115_kerr_cft_closed_forms.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
