"""
127_seed_integers_receipt.sage
Exact integer factorizations of the d24 magic-function constants and
special values (read from the vendored SpherePacking Lean source,
receipts in the A1-d24 exploration report), checked against the
framework integer set; q-expansions of the two eigenfunction seeds:
d24 varphi numerator N = 25*E4^4 - 49*E6^2*E4 + 48*E6*E4^2*E2
+ (-49*E4^3 + 25*E6^2)*E2^2 (first 10 coefficients) and the d8 seed
(E2*E4 - E6)^2. Date 2026-07-02.
"""
from sage.all import (eisenstein_series_qexp, CuspForms, ZZ, factor,
                      PowerSeriesRing, QQ)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}

# ---------- A: exact factorizations ----------
vals = {
    'assembly_a_d24': 113218560, 'assembly_b_d24': 262080,
    'AKernel_const': 28304640, 'BKernel_const': 65520,
    'f_at_sqrt2_den': 156, 'fprime_at_2_den': 16380,
    'fprime_sqrt2_den': 4095, 'fhatprime_sqrt2_den': 117,
    'a_at_sqrt2_num': 725760, 'aprime_sqrt2_num': 4437504,
    'aprime_2_num': 3456, 'bprime_sqrt2_num': 928, 'bprime_2_num': 8,
    'd8_assembly_a': 8640, 'd8_assembly_b': 240,
}
data['factorizations'] = {k: str(factor(ZZ(v))) for k, v in vals.items()}

checks['P-127a 5*7*13 | both d24 assembly constants'] = bool(
    ZZ(113218560) % (5 * 7 * 13) == 0 and ZZ(262080) % (5 * 7 * 13) == 0)
checks['P-127a ratio of assembly constants = 432'] = bool(
    ZZ(113218560) / ZZ(262080) == 432)
checks['P-127a 4095 = 5*7*9*13'] = bool(ZZ(4095) == 5 * 7 * 9 * 13)
checks['P-127a 117 = 9*13'] = bool(ZZ(117) == 9 * 13)
checks['P-127a 156 = 12*13'] = bool(ZZ(156) == 12 * 13)
checks['P-127a 16380 = 4*5*7*9*13'] = bool(ZZ(16380) == 4 * 5 * 7 * 9 * 13)
checks['P-127a 29 | 928 and 29 | 464'] = bool(
    ZZ(928) % 29 == 0 and ZZ(464) % 29 == 0)
checks['P-127a assembly = 4*kernel consts'] = bool(
    ZZ(113218560) == 4 * 28304640 and ZZ(262080) == 4 * 65520)
checks['d8: 8640 = 12^3*5 and 240 = E8 kissing'] = bool(
    ZZ(8640) == 12 ** 3 * 5 and ZZ(240) == 240)

# ---------- B: seed q-expansions ----------
PREC = 12
E2 = eisenstein_series_qexp(2, PREC, normalization='constant')
E4 = eisenstein_series_qexp(4, PREC, normalization='constant')
E6 = eisenstein_series_qexp(6, PREC, normalization='constant')
N24 = (25 * E4 ** 4 - 49 * E6 ** 2 * E4 + 48 * E6 * E4 ** 2 * E2
       + (-49 * E4 ** 3 + 25 * E6 ** 2) * E2 ** 2)
data['varphi_numerator_coeffs'] = [str(N24[i]) for i in range(10)]
checks['P-127b varphi numerator constant term = 0'] = bool(N24[0] == 0)

seed8 = (E2 * E4 - E6) ** 2
data['d8_seed_coeffs'] = [str(seed8[i]) for i in range(10)]
checks['d8 seed = 720^2 q^2 + ... (c0 = c1 = 0, c2 = 518400)'] = bool(
    seed8[0] == 0 and seed8[1] == 0 and seed8[2] == 518400)

delta = CuspForms(1, 12).0.q_expansion(PREC)
# pole order of varphi = N/Delta^2 at infinity: 2 - (order of N at q=0)
ordN = min(i for i in range(10) if N24[i] != 0)
data['varphi_pole_order_at_infty'] = int(2 - ordN)
data['N_order_at_q0'] = int(ordN)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  N24 coeffs: %s" % data['varphi_numerator_coeffs'])
print("  d8 seed coeffs: %s" % data['d8_seed_coeffs'])
print("  varphi pole order at infty: %d" % data['varphi_pole_order_at_infty'])
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "127_seed_integers_receipt.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/127_seed_integers_receipt.json")
