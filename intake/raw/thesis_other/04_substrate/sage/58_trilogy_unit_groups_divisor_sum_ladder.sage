# =============================================================================
# 58_trilogy_unit_groups_divisor_sum_ladder.sage
# Cross-check: schmidt2026's shell-count trilogy leading factors {6,24,240}
# against the framework dimensional ladder (4.4.4) at d = 2, 4, 8.
#
#   Schmidt: number of vectors of norm 2n in the exceptional lattice L^d is
#            kappa(n,d) = |unit group| * (divisor sum), leading factors
#            6, 24, 240 = |Z[omega]^x|, |H^x|, |O^x|  (Eisenstein/Hurwitz/Cayley
#            maximal-order unit groups) = vertices of hexagon / 24-cell / Gosset,
#            divisor exponents 0, 1, 3.  Flagship: E8 theta = E_4, c_8(n)=240 sigma_3(n).
#   framework ladder rungs: d=2 hex kissing 6 = Z_B; d=4 D4 kissing 24 = 2 Z_A;
#            d=8 E8 kissing 240 = |Phi(E8)|.
#
# Kissing numbers computed from the root systems; E8 divisor sum verified against
# the weight-4 Eisenstein series E_4. Raw -> _out/58_...json.
#
# DATE: 2026-07-01
# =============================================================================

from sage.all import *
import json, os

Z_A, Z_B = Integer(12), Integer(6)

# --- kissing numbers of A2, D4, E8 (root counts) ----------------------------
k_A2 = Integer(len(RootSystem(['A', 2]).root_lattice().roots()))
k_D4 = Integer(len(RootSystem(['D', 4]).root_lattice().roots()))
k_E8 = Integer(len(RootSystem(['E', 8]).root_lattice().roots()))
print("kissing: A2=%s  D4=%s  E8=%s" % (k_A2, k_D4, k_E8))

# --- unit-group orders of the three division-algebra maximal orders ----------
u_eisenstein = Integer(6)     # |Z[omega]^x|  (6th roots of unity)
u_hurwitz    = Integer(24)    # |Hurwitz^x|   (binary tetrahedral group 2T; 24-cell)
u_cayley     = Integer(240)   # |O^x|         (Cayley integer units; Gosset 4_21)

checks = {}
checks['A2_kissing_is_6']            = bool(k_A2 == 6)
checks['D4_kissing_is_24']           = bool(k_D4 == 24)
checks['E8_kissing_is_240']          = bool(k_E8 == 240)
checks['kissing_eq_unit_groups']     = bool(k_A2 == u_eisenstein and k_D4 == u_hurwitz and k_E8 == u_cayley)
checks['ladder_hex_6_eq_ZB']         = bool(k_A2 == Z_B)
checks['ladder_D4_24_eq_2ZA']        = bool(k_D4 == 2*Z_A)
checks['ladder_E8_240']              = bool(k_E8 == 240)

# --- E8 flagship: c_8(n) = 240 * sigma_3(n)  (exponent 3) --------------------
prec = 12
E4 = eisenstein_series_qexp(4, prec, normalization='constant')   # 1 + 240 sum sigma_3(n) q^n
c8 = [E4[n] for n in range(prec)]
checks['E8_theta_E4_head_240_2160_6720'] = bool(c8[1] == 240 and c8[2] == 2160 and c8[3] == 6720)
checks['c8_eq_240_sigma3_all_n']         = bool(all(c8[n] == 240*sigma(n, 3) for n in range(1, prec)))

# --- D4 (exp 1) and A2 (exp 0) first shells via lattice theta (bonus) --------
try:
    thD4 = IntegralLattice("D4").theta_series(6).list()   # index = norm; roots at norm 2
    thA2 = IntegralLattice("A2").theta_series(6).list()
    checks['D4_theta_norm2_is_24'] = bool(thD4[2] == 24)
    checks['A2_theta_norm2_is_6']  = bool(thA2[2] == 6)
    d4head, a2head = thD4[:5], thA2[:5]
except Exception as e:
    d4head = a2head = "IntegralLattice theta unavailable: %s" % e
    checks['D4_theta_norm2_is_24'] = None
    checks['A2_theta_norm2_is_6']  = None

print("\n  check                                    result")
print("  " + "-"*52)
for kname, v in checks.items():
    print("  %-42s %s" % (kname, v))
allpass = all(v for v in checks.values() if v is not None)
print("\n  ALL PASS (excluding unavailable): %s" % allpass)
print("\n  trilogy leading factors {6,24,240}, exponents {0,1,3}")
print("  E4 head (c_8): %s" % c8[:6])
print("  240*sigma_3(n) n=1..5: %s" % [240*sigma(n,3) for n in range(1,6)])

# --- save raw ---------------------------------------------------------------
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
raw = {
    "kissing": {"A2": int(k_A2), "D4": int(k_D4), "E8": int(k_E8)},
    "unit_groups": {"eisenstein": int(u_eisenstein), "hurwitz": int(u_hurwitz), "cayley": int(u_cayley)},
    "ladder_rungs": {"d2_hex": int(k_A2), "d4_D4": int(k_D4), "d8_E8": int(k_E8),
                     "ZB": int(Z_B), "two_ZA": int(2*Z_A)},
    "E4_head_c8": [int(x) for x in c8[:6]],
    "240_sigma3_n1_5": [int(240*sigma(n,3)) for n in range(1,6)],
    "exponents": [0, 1, 3],
    "checks": {k: (bool(v) if v is not None else None) for k, v in checks.items()},
    "all_pass": bool(allpass),
}
with open(os.path.join(outdir, "58_trilogy_unit_groups_divisor_sum_ladder.json"), "w") as f:
    json.dump(raw, f, indent=2, default=int)   # coerce any stray Sage Integer
print("\n  saved -> _out/58_trilogy_unit_groups_divisor_sum_ladder.json")
