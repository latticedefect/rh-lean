"""
111_closure_angles_descartes.sage — 2026-07-02

Computes:
  A. 5*arccos(phi/2) vs pi (dps 50).
  B. gap = 2*pi - 5*arccos(1/3): radians, degrees; vs 2*pi/49 (rel dev);
     continued fraction of arccos(1/3)/pi (first 20 terms).
  C. Exact identities in Q(sqrt5): 1/3 - 1/(2*phi) = 1/(6*phi^4) = (7-3*sqrt5)/12;
     phi^4 + phi^-4 = 7; norm(sqrt5 - 2) = -1 (unit).
  D. Descartes angular-deficit totals (= 4*pi): tetrahedron, cube, octahedron,
     icosahedron, cuboctahedron (exact multiples of pi); rhombic dodecahedron
     symbolically (alpha = arccos(1/3) cancels identically).

Output: _out/111_closure_angles_descartes.json
"""

import json, os
from mpmath import mp, mpf, acos as macos, pi as mpi, sqrt as msqrt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 111, "date": "2026-07-02", "checks": {}}

mp.dps = 50

# ---------- A. pentagon closure ----------
phi_mp = (1 + msqrt(5)) / 2
five_acos = 5 * macos(phi_mp / 2)
receipt["checks"]["A_pentagon_closure"] = {
    "five_arccos_phi_half": mp.nstr(five_acos, 40),
    "pi": mp.nstr(mpi, 40),
    "abs_dev": mp.nstr(abs(five_acos - mpi), 6)}
print("A  5*arccos(phi/2) - pi =", mp.nstr(abs(five_acos - mpi), 6))

# ---------- B. tetrahedral non-closure ----------
alpha = macos(mpf(1) / 3)
gap = 2 * mpi - 5 * alpha
approx = 2 * mpi / 49
receipt["checks"]["B_tetrahedral_gap"] = {
    "arccos_1_3_rad": mp.nstr(alpha, 30),
    "arccos_1_3_deg": mp.nstr(alpha * 180 / mpi, 20),
    "gap_rad": mp.nstr(gap, 30),
    "gap_deg": mp.nstr(gap * 180 / mpi, 20),
    "two_pi_over_49": mp.nstr(approx, 30),
    "rel_dev_gap_vs_2pi49": mp.nstr(abs(gap - approx) / approx, 6)}
ratio = alpha / mpi
cf = []
xr = ratio
for _ in range(20):
    ai = int(mp.floor(xr))
    cf.append(int(ai))
    frac = xr - ai
    if frac == 0:
        break
    xr = 1 / frac
receipt["checks"]["B_cf_arccos13_over_pi"] = {"cf_terms": cf,
    "ratio": mp.nstr(ratio, 30)}
print("B  gap =", mp.nstr(gap * 180 / mpi, 10), "deg ; rel dev vs 2pi/49 =",
      receipt["checks"]["B_tetrahedral_gap"]["rel_dev_gap_vs_2pi49"])
print("B  cf(arccos(1/3)/pi) =", cf)

# ---------- C. exact identities in Q(sqrt5) ----------
K.<s5> = QuadraticField(5)
phi = (1 + s5) / 2
idC1 = bool(QQ(1)/3 - 1/(2*phi) == 1/(6*phi**4))
idC2 = bool(QQ(1)/3 - 1/(2*phi) == (7 - 3*s5)/12)
idC3 = bool(phi**4 + phi**(-4) == 7)
idC4 = int((s5 - 2).norm())
receipt["checks"]["C_exact_identities"] = {
    "one_third_minus_half_phi_inv_eq_1_over_6phi4": idC1,
    "eq_7_minus_3sqrt5_over_12": idC2,
    "phi4_plus_phi_minus4_eq_7": idC3,
    "norm_sqrt5_minus_2": idC4}
print("C  1/3-1/(2phi)=1/(6phi^4):", idC1, "; =(7-3sqrt5)/12:", idC2,
      "; phi^4+phi^-4=7:", idC3, "; N(sqrt5-2)=", idC4)

# ---------- D. Descartes deficit totals ----------
# vertex data: list of (count_of_vertices, [face angles at that vertex])
pi_s = pi  # symbolic
polyhedra = {
    "tetrahedron":   [(4, [pi_s/3]*3)],
    "cube":          [(8, [pi_s/2]*3)],
    "octahedron":    [(6, [pi_s/3]*4)],
    "icosahedron":   [(12, [pi_s/3]*5)],
    "cuboctahedron": [(12, [pi_s/3, pi_s/2, pi_s/3, pi_s/2])],
}
D_res = {}
for name, verts in polyhedra.items():
    total = sum(cnt * (2*pi_s - sum(angles)) for cnt, angles in verts)
    D_res[name] = {"total_deficit_over_pi": str((total/pi_s).simplify_full()),
                   "equals_4pi": bool((total - 4*pi_s).simplify_full() == 0)}
    print("D  %-16s total deficit = %s * pi" % (name, D_res[name]["total_deficit_over_pi"]))
# rhombic dodecahedron: alpha symbolic; 6 vertices with 4 acute (alpha),
# 8 vertices with 3 obtuse (pi - alpha)
a = var('a')
total_rd = 6*(2*pi_s - 4*a) + 8*(2*pi_s - 3*(pi_s - a))
total_rd = total_rd.simplify_full()
D_res["rhombic_dodecahedron"] = {
    "total_deficit": str(total_rd),
    "equals_4pi_identically_in_alpha": bool((total_rd - 4*pi_s).simplify_full() == 0)}
print("D  rhombic dodeca   total deficit =", total_rd, "(alpha cancels)")
receipt["checks"]["D_descartes_4pi"] = D_res

# ---------- save ----------
def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, float):
        return o
    return o if isinstance(o, (str, int)) else str(o)

path = os.path.join(OUT, "111_closure_angles_descartes.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path)
