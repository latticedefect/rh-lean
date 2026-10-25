# =============================================================================
# 29_weyl_ricci_higher_primes.sage
# Verify the Weyl-Ricci curvature decomposition at higher Hecke primes
# q = 11, 13, 17, 19, 23, 29 (the E8 Coxeter exponents beyond the four forces)
#
# Weyl (conformal): q^2 - 3q + 1  (orbit-a polynomial at T = q - 2)
# Ricci (matter):   Norm(a_q(f_6)) from the golden eigenform at level 167
# SUM = R(q) = the full curvature at Hecke frequency q
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

print("=" * 72)
print(" WEYL-RICCI DECOMPOSITION: HIGHER HECKE PRIMES")
print("=" * 72)

# Find the golden eigenform at level 167
N = Newforms(167, 2, names='a')
golden_form = None
for f in N:
    K_f = f.base_ring()
    if hasattr(K_f, 'degree') and K_f.degree() == 2:
        minpoly = K_f.defining_polynomial()
        coeffs = list(minpoly)
        if len(coeffs) == 3 and coeffs[0] == -1 and coeffs[1] == 1 and coeffs[2] == 1:
            golden_form = f
            break

assert golden_form is not None, "Golden eigenform not found"
print(f"  Golden eigenform found at level 167")

# Framework constant dictionary for identification
framework = {
    -2: "-q = -sigma1^(b)",
    0: "RICCI FLAT",
    1: "1 (unit)",
    -1: "-1 (unit)",
    2: "q = sigma1^(b)",
    3: "n_c",
    4: "sigma1",
    -4: "-sigma1",
    5: "S",
    -5: "-S",
    6: "Z_B",
    7: "b",
    8: "rank(E8)",
    9: "n_c^2 = h^v(F4)",
    10: "mod_deg(E197)",
    11: "beta0",
    12: "Z_A",
    13: "N_+ = F7",
    14: "dim(G2)",
    15: "H(167)",
    17: "H(197)",
    18: "h(E7)",
    19: "m6",
    20: "sigma1*S = N_B2",
    21: "n_c*b",
    23: "H(263)",
    24: "2*Z_A = dim(Leech)",
    25: "S^2",
    26: "dim(F4_fund)",
    27: "n_c^3 = |det B2|",
    28: "sigma1*b = dim(SO8)",
    29: "m8 = H(349)",
    30: "h(E8)",
    34: "sigma3",
    36: "Z_B^2 = n_c*Z_A",
    42: "n_c*dim(G2)",
    47: "L8",
    48: "|Phi(F4)| = |2O|",
    50: "sigma2",
    54: "Q_b'(1)",
    56: "dim(E7_fund)",
    60: "|A5| = S*Z_A",
    72: "alpha_s^{-2}",
    84: "Z_A*b",
    89: "F_11",
    107: "n_e",
    120: "|2I| = sum(m_i)",
    133: "dim(E7)",
    137: "alpha^{-1}_bb",
    143: "beta0*N+",
    144: "Z_A^2 = N_B6",
    240: "|Phi(E8)|",
    248: "dim(E8)",
    273: "m_pi/m_e",
    278: "sigma4",
}

def identify(n):
    if n in framework:
        return framework[n]
    if -n in framework:
        return "-" + framework[-n]
    return str(n)

# ═══════════════════════════════════════════════════════════════════════
# 1. FULL TABLE: all primes from 2 to 47
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 FULL CURVATURE TABLE:")
print(f"\n  {'q':>4s}  {'Weyl':>8s}  {'Ricci':>8s}  {'R(q)':>8s}  {'Weyl ID':>20s}  {'Ricci ID':>12s}  {'R(q) ID'}")
print("  " + "-" * 95)

primes_to_check = prime_range(2, 50)
all_results = {}

for q in primes_to_check:
    weyl = int(q**2 - 3*q + 1)
    aq = golden_form[q]
    ricci = int(aq.norm())
    total = weyl + ricci

    all_results[q] = (weyl, ricci, total)
    marker = " <<<" if q in [2,3,5,7] else (" ***" if q in [11,13,17,19,23,29] else "")
    print(f"  {q:4d}  {weyl:8d}  {ricci:8d}  {total:8d}  {identify(weyl):>20s}  {identify(ricci):>12s}  {identify(total)}{marker}")

# ═══════════════════════════════════════════════════════════════════════
# 2. THE HIGHER PRIMES: q = 11, 13, 17, 19, 23, 29
#    These are the E8 Coxeter exponents
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" §2 FOCUS: E8 COXETER EXPONENT PRIMES")
print("=" * 72)

coxeter_primes = [7, 11, 13, 17, 19, 23, 29]
e8_exponents = [1, 7, 11, 13, 17, 19, 23, 29]

print(f"\n  E8 Coxeter exponents: {e8_exponents}")
print(f"  Primes among them:   {coxeter_primes}")

print(f"\n  {'q':>4s}  {'Weyl':>8s}  {'Ricci':>8s}  {'R(q)':>8s}  {'Weyl ID':>20s}  {'Ricci ID':>12s}  {'R(q) ID'}")
print("  " + "-" * 95)

for q in coxeter_primes:
    w, r, t = all_results[q]
    print(f"  {q:4d}  {w:8d}  {r:8d}  {t:8d}  {identify(w):>20s}  {identify(r):>12s}  {identify(t)}")

# ═══════════════════════════════════════════════════════════════════════
# 3. STRUCTURE ANALYSIS
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" §3 STRUCTURE ANALYSIS")
print("=" * 72)

# Check: Weyl is monotonically increasing
weyl_vals = [(q, all_results[q][0]) for q in primes_to_check]
monotone = all(weyl_vals[i][1] < weyl_vals[i+1][1] for i in range(len(weyl_vals)-1))
print(f"\n  Weyl is strictly monotone increasing: {monotone}")

# Check: |Ricci| bounded by 4q (Ramanujan)
print(f"\n  Ramanujan bound |Ricci| <= 4q:")
for q in primes_to_check:
    _, ricci, _ = all_results[q]
    bound = 4*q
    ok = abs(ricci) <= bound
    if not ok:
        print(f"    q={q}: |Ricci|={abs(ricci)} > 4q={bound}  VIOLATION!")
    elif q in [2,3,5,7,11,13,17]:
        print(f"    q={q}: |Ricci|={abs(ricci)} <= 4q={bound}  ✓  (saturation: {float(abs(ricci))/bound:.3f})")

# Weyl dominance fraction at each force
print(f"\n  Weyl dominance fraction |Weyl|/|R(q)| at each force:")
for q in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
    w, r, t = all_results[q]
    if t != 0:
        frac = float(abs(w))/float(abs(t))
        print(f"    q={q}: Weyl/R = {abs(w)}/{abs(t)} = {frac:.3f}  {'(conformal dominates)' if frac > 0.7 else '(balanced)' if frac > 0.3 else '(matter dominates)'}")
    else:
        print(f"    q={q}: R(q) = 0  (RICCI FLAT — exact cancellation)")

# ═══════════════════════════════════════════════════════════════════════
# 4. SUM RULES AND PATTERNS
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" §4 SUM RULES")
print("=" * 72)

# Sum of R(q) over the four forces
four_forces = [2, 3, 5, 7]
R_sum_4 = sum(all_results[q][2] for q in four_forces)
print(f"\n  Sum R(q) over four forces {{2,3,5,7}}: {R_sum_4}")
print(f"    = {identify(R_sum_4)}")

# Sum over all E8 Coxeter exponent primes
R_sum_cox = sum(all_results[q][2] for q in coxeter_primes)
print(f"\n  Sum R(q) over Coxeter primes {{7,11,13,17,19,23,29}}: {R_sum_cox}")
print(f"    = {identify(R_sum_cox)}")

# Weyl sum over four forces
W_sum_4 = sum(all_results[q][0] for q in four_forces)
print(f"\n  Sum Weyl over four forces: {W_sum_4}")
print(f"    = {identify(W_sum_4)}")

# Ricci sum over four forces
Ri_sum_4 = sum(all_results[q][1] for q in four_forces)
print(f"\n  Sum Ricci over four forces: {Ri_sum_4}")
print(f"    = {identify(Ri_sum_4)}")

# Product of R(q) at the four forces (skipping R(3) = 0)
R_nonzero = [all_results[q][2] for q in [2, 5, 7]]
R_prod = 1
for v in R_nonzero:
    R_prod *= v
print(f"\n  Product R(2)*R(5)*R(7) = {int(R_prod)}")
print(f"    = (-2)*12*34 = {(-2)*12*34}")
print(f"    = {identify(int(R_prod))}")

# ═══════════════════════════════════════════════════════════════════════
# 5. KEY QUESTION: do higher-prime R(q) land on framework constants?
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" §5 FRAMEWORK IDENTIFICATION AT HIGHER PRIMES")
print("=" * 72)

higher = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
for q in higher:
    w, r, t = all_results[q]
    w_id = identify(w)
    r_id = identify(r)
    t_id = identify(t)
    is_fw = (t in framework) or (-t in framework)
    marker = " ★ FRAMEWORK" if is_fw else ""
    print(f"  q={q:3d}: R = {w} + {r} = {t:6d}  [{t_id}]{marker}")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
