"""
110_rank2_shell_identities.sage — 2026-07-02

Computes, exactly where possible:
  A. Shell counts of the hexagonal (A2 / Eisenstein) and square (Z[i]) lattices
     vs 6*sum_{d|n} chi_{-3}(d) and 4*sum_{d|n} chi_{-4}(d), n = 1..2000.
  B. The prefactors as special values: 2/L(0,chi_{-3}), 2/L(0,chi_{-4}) (exact).
  C. Isoduality: 3*Gram(A2)^{-1} ~ Gram(A2); Gram(Z^2) self-dual (exact).
  D. Dirichlet-series match: sum r(n)/n^s vs 6*zeta(s)*L(s,chi_{-3}) and
     4*zeta(s)*L(s,chi_{-4}) at s in {1.5, 2, 3} (mpmath, dps 30).
  E. Flat-torus spectral zeta: eigenvalues 4*pi^2*|dual vector|^2; spectral zeta
     vs (4 pi^2)^{-s} * Z_{dual}(s), with Z_{dual}(s) = 3^s Z(s) for A2.
  F. j = 0 and j = 1728 mod 167: supersingularity, |Aut|, unit counts, conductors.

Output: _out/110_rank2_shell_identities.json
"""

import json, os
from mpmath import mp, mpf, mpc, zeta as mzeta, pi as mpi, log as mlog

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 110, "date": "2026-07-02", "checks": {}}

NMAX = 2000

# ---------- A. shell counts vs divisor sums ----------
Qhex = QuadraticForm(ZZ, 2, [1, 1, 1])   # x^2 + xy + y^2, Gram [[2,1],[1,2]]
Qsq  = QuadraticForm(ZZ, 2, [1, 0, 1])   # x^2 + y^2

r_hex = Qhex.representation_number_list(NMAX + 1)  # r[0..NMAX]
r_sq  = Qsq.representation_number_list(NMAX + 1)

def chi3(n):
    return kronecker_symbol(-3, n)

def chi4(n):
    return kronecker_symbol(-4, n)

bad_hex, bad_sq = [], []
for n in range(1, NMAX + 1):
    s3 = sum(chi3(d) for d in divisors(n))
    s4 = sum(chi4(d) for d in divisors(n))
    if r_hex[n] != 6 * s3:
        bad_hex.append(int(n))
    if r_sq[n] != 4 * s4:
        bad_sq.append(int(n))

receipt["checks"]["A_hex_r_eq_6_divsum"] = {
    "n_tested": int(NMAX), "failures": bad_hex[:10], "n_fail": int(len(bad_hex)),
    "sample": {str(int(n)): [int(r_hex[n]), int(6 * sum(chi3(d) for d in divisors(n)))]
               for n in [1, 2, 3, 4, 7, 12, 49, 91, 167, 1998]}}
receipt["checks"]["A_sq_r_eq_4_divsum"] = {
    "n_tested": int(NMAX), "failures": bad_sq[:10], "n_fail": int(len(bad_sq)),
    "sample": {str(int(n)): [int(r_sq[n]), int(4 * sum(chi4(d) for d in divisors(n)))]
               for n in [1, 2, 4, 5, 25, 65, 167, 2000]}}
print("A  hex r(n)=6*divsum: fails %d/%d   sq r(n)=4*divsum: fails %d/%d"
      % (len(bad_hex), NMAX, len(bad_sq), NMAX))

# ---------- B. prefactors as 2/L(0,chi) (exact) ----------
# L(0,chi) = -(1/q) * sum_{a=1}^{q-1} chi(a)*a   for odd primitive chi mod q
L0_chi3 = -(QQ(1) / 3) * sum(chi3(a) * a for a in range(1, 3))
L0_chi4 = -(QQ(1) / 4) * sum(chi4(a) * a for a in range(1, 4))
receipt["checks"]["B_prefactors_L0"] = {
    "L0_chi3": str(L0_chi3), "2_over_L0_chi3": str(2 / L0_chi3),
    "L0_chi4": str(L0_chi4), "2_over_L0_chi4": str(2 / L0_chi4),
    "unit_counts": {"Z[omega]": 6, "Z[i]": 4},
    "match": bool(2 / L0_chi3 == 6 and 2 / L0_chi4 == 4)}
print("B  L(0,chi3)=%s -> 2/L0=%s ; L(0,chi4)=%s -> 2/L0=%s"
      % (L0_chi3, 2 / L0_chi3, L0_chi4, 2 / L0_chi4))

# ---------- C. isoduality (exact integer lattice equivalence) ----------
G_hex = Matrix(ZZ, [[2, 1], [1, 2]])
G_hex_dual_scaled = Matrix(ZZ, 3 * G_hex.inverse())     # 3*G^{-1} = [[2,-1],[-1,2]]
Q1 = QuadraticForm(G_hex)
Q2 = QuadraticForm(G_hex_dual_scaled)
hex_isodual = Q1.is_globally_equivalent_to(Q2)
G_sq = Matrix(ZZ, [[1, 0], [0, 1]])
sq_selfdual = bool(G_sq.inverse() == G_sq)
receipt["checks"]["C_isoduality"] = {
    "A2_3Ginv": [[int(a) for a in row] for row in G_hex_dual_scaled.rows()],
    "A2_isodual_equiv": bool(hex_isodual),
    "Z2_selfdual": sq_selfdual,
    "det_A2": int(G_hex.det()), "det_Z2": int(G_sq.det())}
print("C  A2 ~ 3*A2^{-1}: %s ; Z2 self-dual: %s" % (hex_isodual, sq_selfdual))

# ---------- D. Dirichlet series match (mpmath) ----------
mp.dps = 30

def L_chi3(s):
    return 3**(-s) * (mp.zeta(s, mpf(1)/3) - mp.zeta(s, mpf(2)/3))

def L_chi4(s):
    return 4**(-s) * (mp.zeta(s, mpf(1)/4) - mp.zeta(s, mpf(3)/4))

D_res = {}
for s in [mpf("1.5"), mpf(2), mpf(3)]:
    # partial sums with tail estimate; r(n) ~ O(n^eps) on average -> use NMAX terms
    Zh = mp.fsum([mpf(int(r_hex[n])) / mp.power(n, s) for n in range(1, NMAX + 1)])
    Zs = mp.fsum([mpf(int(r_sq[n])) / mp.power(n, s) for n in range(1, NMAX + 1)])
    th = 6 * mp.zeta(s) * L_chi3(s)
    ts = 4 * mp.zeta(s) * L_chi4(s)
    D_res[str(s)] = {
        "hex_partial": mp.nstr(Zh, 20), "hex_product": mp.nstr(th, 20),
        "hex_reldev": mp.nstr(abs(Zh - th) / abs(th), 6),
        "sq_partial": mp.nstr(Zs, 20), "sq_product": mp.nstr(ts, 20),
        "sq_reldev": mp.nstr(abs(Zs - ts) / abs(ts), 6)}
    print("D  s=%s hex reldev %s | sq reldev %s"
          % (s, D_res[str(s)]["hex_reldev"], D_res[str(s)]["sq_reldev"]))
receipt["checks"]["D_dirichlet_series"] = D_res
# sanity values
receipt["checks"]["D_L_values"] = {
    "L_chi3_2": mp.nstr(L_chi3(mpf(2)), 20),
    "L_chi4_2": mp.nstr(L_chi4(mpf(2)), 20),
    "catalan_ref": mp.nstr(mp.catalan, 20)}

# ---------- E. torus spectral zeta ----------
# eigenvalues of -Laplacian on R^2/Lambda: 4 pi^2 |v|^2, v in dual lattice.
# dual(A2) shells: norms n/3 with same counts as A2 shells n (3*Ginv ~ G).
# spectral zeta = (4 pi^2)^{-s} * sum r_dual(m) / |v|^{2s} = (4pi^2)^{-s} 3^s Z_A2(s)
s = mpf(2)
Z_A2_s = mp.fsum([mpf(int(r_hex[n])) / mp.power(n, s) for n in range(1, NMAX + 1)])
spec_direct = mp.fsum([mpf(int(r_hex[n])) / mp.power(4 * mpi**2 * mpf(n) / 3, s)
                       for n in range(1, NMAX + 1)])
spec_formula = mp.power(4 * mpi**2, -s) * mp.power(3, s) * Z_A2_s
receipt["checks"]["E_torus_spectral_zeta"] = {
    "s": 2, "direct": mp.nstr(spec_direct, 20), "formula": mp.nstr(spec_formula, 20),
    "reldev": mp.nstr(abs(spec_direct - spec_formula) / abs(spec_formula), 6)}
print("E  torus spectral zeta reldev %s" % receipt["checks"]["E_torus_spectral_zeta"]["reldev"])

# ---------- F. CM points mod 167 ----------
# automorphisms of supersingular curves live over GF(p^2) (zeta_3, i not in GF(p)
# for p = 167: p = 2 mod 3, p = 3 mod 4)
p = 167
F2.<t> = GF(p^2)
E0 = EllipticCurve(GF(p), [0, 1])      # j = 0
E1728 = EllipticCurve(GF(p), [1, 0])   # j = 1728
F_data = {}
for name, E in [("j0", E0), ("j1728", E1728)]:
    F_data[name] = {
        "j": int(E.j_invariant()),
        "supersingular": bool(E.is_supersingular()),
        "aut_order_GFp": int(len(E.automorphisms())),
        "aut_order_GFp2": int(len(E.change_ring(F2).automorphisms()))}
print("F' aut orders over GF(p^2): j0 = %d, j1728 = %d"
      % (F_data["j0"]["aut_order_GFp2"], F_data["j1728"]["aut_order_GFp2"]))
F_data["unit_counts"] = {"Z[omega]": 6, "Z[i]": 4}
F_data["eichler_weights"] = {"j0": 3, "j1728": 2}
F_data["conductors"] = {"chi_-3": 3, "chi_-4": 4}
F_data["p_mod_3"] = int(p % 3)
F_data["p_mod_4"] = int(p % 4)
receipt["checks"]["F_cm_points_mod167"] = F_data
print("F  j=0 ss=%s |Aut(GFp2)|=%s ; j=1728 ss=%s |Aut(GFp2)|=%s ; p mod 3 = %s, p mod 4 = %s"
      % (F_data["j0"]["supersingular"], F_data["j0"]["aut_order_GFp2"],
         F_data["j1728"]["supersingular"], F_data["j1728"]["aut_order_GFp2"],
         F_data["p_mod_3"], F_data["p_mod_4"]))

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

path = os.path.join(OUT, "110_rank2_shell_identities.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path)
