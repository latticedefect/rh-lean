"""
Framework-integer factorization of the Leech lattice kissing number 196560
and higher theta-function shell counts.
2026-06-29

Computes:
  (1) 196560 = 240 * 819 = |Phi(E8)| * b * h^v(F4) * N_+
  (2) Leech theta coefficients via Theta_Leech = E_12 - (65520/691) Delta
  (3) Framework factorization of each shell count
  (4) Shell 1 = 0 (rootless property)
  (5) Ratio 196560/240 = 819 (Leech-over-E8 multiplier)
  (6) Laminated kissing ladder factorizations

References:
  SpherePacking (Lean): thetaCoeff_two_eq_196560_of_even_unimodular_rootless
  SpherePacking (Lean): minShell_ncard_eq_196560_of_even_unimodular_rootless
  Thesis Ch4 S4.4.3-4.4.4: Leech kissing = 240*7*9*13, laminated ladder
"""

import sys
from sage.all import (
    ModularForms, CuspForms, QQ, ZZ, factor, divisors, sigma,
    Integer, RealField, matrix, RR
)

RF = RealField(50)

# ─── output tee ─────────────────────────────────────────────────────────────
import os
OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT_DIR, exist_ok=True)
OUT_PATH = os.path.join(OUT_DIR, "71_leech_kissing_framework.txt")

class Tee:
    def __init__(self, path):
        self.file = open(path, "w")
        self.stdout = sys.stdout
    def write(self, s):
        self.stdout.write(s)
        self.file.write(s)
    def flush(self):
        self.stdout.flush()
        self.file.flush()
    def close(self):
        self.file.close()
        sys.stdout = self.stdout

tee = Tee(OUT_PATH)
sys.stdout = tee

# ─── framework constants ────────────────────────────────────────────────────
n_c    = 3        # color number
S      = 5        # coplanar count
b      = 7        # frustration count
Z_A    = 12       # FCC kissing number
Z_B    = 6        # FCC interface coordination
N_plus = 13       # localization cluster
H_167  = 15       # class number H(167)
beta_0 = 11       # QCD 1-loop coefficient
hv_F4  = 9        # dual Coxeter number of F4
h_E7   = 18       # Coxeter number of E7
Phi_E8 = 240      # |Phi(E8)| = E8 root count
sig1   = 4        # Tr(B) = sigma_1

print("=" * 78)
print(" LEECH KISSING NUMBER: framework-integer factorization")
print("=" * 78)

# ═════════════════════════════════════════════════════════════════════════════
# S1. PRIMARY FACTORIZATION: 196560 = 240 * 7 * 9 * 13
# ═════════════════════════════════════════════════════════════════════════════

K_Leech = 196560
K_E8    = 240

print(f"\n{'='*78}")
print(f" S1. PRIMARY FACTORIZATION")
print(f"{'='*78}")

print(f"\n  196560 = {factor(K_Leech)}")
print(f"         = 2^4 * 3^3 * 5 * 7 * 13")

# Thesis canonical form: 240 * 7 * 9 * 13
prod_thesis = Phi_E8 * b * hv_F4 * N_plus
assert prod_thesis == K_Leech, f"FAIL: 240*7*9*13 = {prod_thesis}"
print(f"\n  Thesis form:  196560 = |Phi(E8)| * b * h^v(F4) * N_+")
print(f"                       = {Phi_E8} * {b} * {hv_F4} * {N_plus} = {prod_thesis}")

# Alternative form: 144 * 1365 = Z_A^2 * (n_c * S * b * N_+)
prod_alt = Z_A**2 * (n_c * S * b * N_plus)
assert prod_alt == K_Leech, f"FAIL: Z_A^2 * n_c*S*b*N_+ = {prod_alt}"
print(f"\n  Alternative:  196560 = Z_A^2 * (n_c * S * b * N_+)")
print(f"                       = {Z_A}^2 * ({n_c} * {S} * {b} * {N_plus})")
print(f"                       = {Z_A**2} * {n_c * S * b * N_plus} = {prod_alt}")

# Relationship between the two forms
assert Z_A * sig1 * S == Phi_E8
print(f"\n  Connection:  240 = Z_A * sigma_1 * S = {Z_A} * {sig1} * {S} = {Z_A * sig1 * S}")
print(f"    thesis form uses 240 = Z_A * 20;  alternative uses Z_A^2 = 144")
print(f"    both decompose 2^4 * 3^3 * 5 * 7 * 13 into framework products")

# 1365 and 819
val_1365 = n_c * S * b * N_plus
val_819  = b * hv_F4 * N_plus
print(f"\n  1365 = n_c * S * b * N_+ = {n_c} * {S} * {b} * {N_plus}")
print(f"   819 = b * h^v(F4) * N_+ = {b} * {hv_F4} * {N_plus}")
print(f"  1365 / 819 = {QQ(val_1365)/QQ(val_819)} = n_c * S / h^v(F4) = {n_c}*{S}/{hv_F4} = {QQ(n_c*S)/QQ(hv_F4)}")

# ═════════════════════════════════════════════════════════════════════════════
# S2. LEECH THETA FUNCTION: coefficients via modular forms
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" S2. LEECH THETA FUNCTION COEFFICIENTS")
print(f"{'='*78}")

N_SHELLS = 12
PREC = N_SHELLS + 2

# Theta_Leech = E_12 - (65520/691) * Delta
M12 = ModularForms(1, 12)
E12 = M12.eisenstein_subspace().0.qexp(PREC)
E12 = E12 / E12[0]  # normalize so constant term = 1
Delta = CuspForms(1, 12).0.qexp(PREC)
c_ratio = QQ(65520) / QQ(691)
Theta = E12 - c_ratio * Delta

print(f"\n  Theta_Leech = E_12 - (65520/691) * Delta")
print(f"  65520/691 = {float(c_ratio):.6f}")
print(f"  65520 = {factor(65520)}  (= 196560 / n_c = {K_Leech // n_c})")
assert 65520 == K_Leech // n_c
print(f"  691 is prime: {ZZ(691).is_prime()}")

print(f"\n  Shell coefficients (norm^2 = 2n, count = Theta[n]):")
print("  %5s %6s %14s  %-40s" % ("shell", "norm^2", "count", "factorization"))
print("  " + "-" * 70)

shell_counts = {}
for n in range(N_SHELLS):
    count = int(Theta[n])
    shell_counts[n] = count
    if count == 0:
        fac_str = "0"
    elif count == 1:
        fac_str = "1"
    else:
        fac_str = str(factor(count))
    label = ""
    if n == 0:
        label = "  (zero vector)"
    elif n == 1:
        label = "  (ROOTLESS)"
    elif n == 2:
        label = "  (kissing number)"
    norm_sq = 2 * n
    print("  %5d %6d %14d  %-40s%s" % (n, norm_sq, count, fac_str, label))

# Verify all coefficients are non-negative integers (lattice theta property)
all_ok = all(shell_counts[n] >= 0 for n in range(N_SHELLS))
all_int = all(Theta[n] in ZZ for n in range(N_SHELLS))
print(f"\n  All coefficients >= 0: {all_ok}")
print(f"  All coefficients in Z: {all_int}")

# ═════════════════════════════════════════════════════════════════════════════
# S3. FRAMEWORK FACTORIZATION OF SHELL COUNTS
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" S3. FRAMEWORK FACTORIZATION OF EACH SHELL COUNT")
print(f"{'='*78}")

# Shell 2 (kissing): 196560 = 240 * 819
c2 = shell_counts[2]
assert c2 == K_Leech
r2 = c2 // Phi_E8
print(f"\n  Shell 2 (norm^2=4, kissing number):")
print(f"    {c2} = {Phi_E8} * {r2}")
print(f"    {Phi_E8} = |Phi(E8)|")
print(f"    {r2} = {factor(r2)} = b * h^v(F4) * N_+ = {b} * {hv_F4} * {N_plus}")
assert r2 == b * hv_F4 * N_plus

# Shell 3: 16773120
c3 = shell_counts[3]
print(f"\n  Shell 3 (norm^2=6):")
print(f"    {c3} = {factor(c3)}")
r3 = c3 // Phi_E8
print(f"    {c3} / {Phi_E8} = {r3} = {factor(r3)}")
r3b = c3 // K_Leech
print(f"    {c3} / {K_Leech} = {r3b} (ratio shell3/shell2)")
# Check divisibility by framework integers
for name, val in [("n_c", n_c), ("S", S), ("b", b), ("Z_A", Z_A),
                  ("N_+", N_plus), ("|Phi(E8)|", Phi_E8), ("H(167)", H_167),
                  ("beta_0", beta_0), ("h^v(F4)", hv_F4)]:
    if c3 % val == 0:
        q = c3 // val
        print(f"    {c3} / {name}({val}) = {q} = {factor(q)}")

# Shell 4: 398034000
c4 = shell_counts[4]
print(f"\n  Shell 4 (norm^2=8):")
print(f"    {c4} = {factor(c4)}")
r4 = c4 // Phi_E8
print(f"    {c4} / {Phi_E8} = {r4} = {factor(r4)}")

# General: all shells divisible by 240?
print(f"\n  Divisibility by |Phi(E8)| = 240:")
for n in range(2, N_SHELLS):
    c = shell_counts[n]
    if c == 0:
        continue
    div240 = (c % Phi_E8 == 0)
    q = c // Phi_E8 if div240 else "N/A"
    print(f"    shell {n}: {c:>14} / 240 = {str(q):>10}  div? {div240}")

# ═════════════════════════════════════════════════════════════════════════════
# S4. SHELL 1 = 0 (ROOTLESS PROPERTY)
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" S4. ROOTLESS PROPERTY: shell 1 (norm^2=2) count = 0")
print(f"{'='*78}")

c1 = shell_counts[1]
print(f"\n  Theta_Leech coefficient at q^1 = {c1}")
assert c1 == 0, f"FAIL: rootless property violated, shell 1 = {c1}"
print(f"  VERIFIED: no norm-2 vectors (rootless)")
print(f"  Lean: Rootless L := forall v in L, ||v||^2 != 2")
print(f"  Lean theorem: thetaCoeff_two_eq_196560_of_even_unimodular_rootless")
print(f"    requires (hRootless : Rootless L)")

# E8 for comparison: shell 1 has 240 roots
print(f"\n  Comparison with E8:")
# E8 theta = Theta_E8(q) = 1 + 240 q + 2160 q^2 + ...
# E8 theta = E_4 (Eisenstein series of weight 4)
M4 = ModularForms(1, 4)
E4 = M4.eisenstein_subspace().0.qexp(PREC)
E4 = E4 / E4[0]
e8_shells = {n: int(E4[n]) for n in range(N_SHELLS)}
print(f"  E8 theta coefficients (Theta_E8 = E_4):")
for n in range(6):
    print(f"    shell {n} (norm^2={2*n}): {e8_shells[n]}")
print(f"  E8 has {e8_shells[1]} roots at norm^2=2 (NOT rootless)")
print(f"  Leech has {c1} roots at norm^2=2 (rootless)")

# ═════════════════════════════════════════════════════════════════════════════
# S5. RATIO 196560/240 = 819 (LEECH-OVER-E8 MULTIPLIER)
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" S5. LEECH-OVER-E8 MULTIPLIER: 196560 / 240 = 819")
print(f"{'='*78}")

ratio = K_Leech // K_E8
assert K_Leech == K_E8 * ratio
print(f"\n  196560 / 240 = {ratio}")
print(f"  {ratio} = {factor(ratio)}")
print(f"  819 = b * h^v(F4) * N_+ = {b} * {hv_F4} * {N_plus} = {b * hv_F4 * N_plus}")
assert ratio == b * hv_F4 * N_plus

# Other readings of 819
print(f"\n  Other framework readings of 819:")
print(f"    819 = 3^2 * 7 * 13 = n_c^2 * b * N_+ = {n_c**2 * b * N_plus}")
assert ratio == n_c**2 * b * N_plus
divs_819 = divisors(819)
print(f"    divisors of 819: {divs_819}")
print(f"    number of divisors: {len(divs_819)} = Z_A")

# The multiplier interpretation from thesis:
# "the gauge frustration (b=7), the F4 matter side (h^v(F4)=9),
#  and the localization cluster (N_+=13)"
print(f"\n  Thesis interpretation (Ch4 S4.4.4):")
print(f"    819 separates the 24D Leech top from the 8D E8 crystal")
print(f"    = b (frustration) * h^v(F4) (matter) * N_+ (localization)")

# ═════════════════════════════════════════════════════════════════════════════
# S6. LAMINATED KISSING LADDER FACTORIZATIONS
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" S6. LAMINATED KISSING LADDER")
print(f"{'='*78}")

# Conway-Sloane laminated lattice kissing numbers (canonical dimensions)
ladder = [
    (24, "Leech",       196560),
    (16, "Barnes-Wall", 4320),
    ( 8, "E8",          240),
    ( 4, "D4 (24-cell)", 24),
    ( 3, "FCC",         12),
    ( 2, "hex",         6),
    ( 1, "Z",           2),
]

print(f"\n  {'dim':>3}  {'lattice':<15} {'kissing':>8}  {'factorization':<35} {'framework reading'}")
print(f"  {'-'*95}")
for dim, name, kiss in ladder:
    fac = str(factor(kiss)) if kiss > 1 else "1"
    # Framework reading
    if dim == 24:
        reading = f"|Phi(E8)| * b * h^v(F4) * N_+ = {Phi_E8}*{b}*{hv_F4}*{N_plus}"
    elif dim == 16:
        reading = f"|Phi(E8)| * h(E7) = {Phi_E8}*{h_E7}"
        assert kiss == Phi_E8 * h_E7
    elif dim == 8:
        reading = f"|Phi(E8)|"
    elif dim == 4:
        reading = f"2 * Z_A = 2*{Z_A}"
    elif dim == 3:
        reading = f"Z_A"
    elif dim == 2:
        reading = f"Z_B"
    elif dim == 1:
        reading = f"q (2-isogeny)"
    else:
        reading = ""
    print(f"  {dim:>3}  {name:<15} {kiss:>8}  {fac:<35} {reading}")

# Ratios between consecutive rootful rungs
print(f"\n  Rootful-rung ratios (divisible by 240):")
rootful = [(24, 196560), (16, 4320), (8, 240)]
for i in range(len(rootful) - 1):
    d1, k1 = rootful[i]
    d2, k2 = rootful[i+1]
    r = k1 // k2
    print(f"    Lambda_{d1}/Lambda_{d2} = {k1}/{k2} = {r} = {factor(r)}")

# All rootful are 240 * something
print(f"\n  All rootful rungs = 240 * framework integer:")
for dim, kiss in rootful:
    mult = kiss // 240
    print(f"    dim {dim}: {kiss} = 240 * {mult} = 240 * {factor(mult) if mult > 1 else '1'}")

# ═════════════════════════════════════════════════════════════════════════════
# S7. SHELL-COUNT RATIOS
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" S7. INTER-SHELL RATIOS AND GROWTH")
print(f"{'='*78}")

print("\n  %3s  %14s  %14s  %10s  %s" % ("n", "shell count", "ratio n/(n-1)", "count/240", "factorization of count/240"))
print("  " + "-" * 80)
for n in range(2, N_SHELLS):
    c = shell_counts[n]
    if c == 0:
        continue
    prev_n = n - 1
    prev = shell_counts.get(prev_n, 0)
    if prev > 0:
        ratio_str = "%.2f" % (float(c) / float(prev))
    else:
        ratio_str = "---"
    q240 = c // 240
    q_fac = str(factor(q240))
    print("  %3d  %14d  %14s  %10d  %s" % (n, c, ratio_str, q240, q_fac))

# ═════════════════════════════════════════════════════════════════════════════
# S8. SUMMARY
# ═════════════════════════════════════════════════════════════════════════════

print(f"\n{'='*78}")
print(f" SUMMARY")
print(f"{'='*78}")
print(f"""
  196560 = 2^4 * 3^3 * 5 * 7 * 13
         = |Phi(E8)| * b * h^v(F4) * N_+     (thesis canonical)
         = 240 * 7 * 9 * 13
         = Z_A^2 * n_c * S * b * N_+         (alternative)
         = 144 * 1365

  Rootless: shell 1 (norm^2=2) has 0 vectors
  Kissing:  shell 2 (norm^2=4) has 196560 vectors
  Leech/E8: 196560/240 = 819 = b * h^v(F4) * N_+

  Every shell count (n>=2) is divisible by 240 = |Phi(E8)|.
  The laminated ladder rungs are all framework-integer products.
""")
print("=" * 78)

tee.close()
