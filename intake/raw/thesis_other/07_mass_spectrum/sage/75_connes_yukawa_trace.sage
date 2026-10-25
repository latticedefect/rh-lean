# =============================================================================
# 75_connes_yukawa_trace.sage — Connes-Yukawa trace a=165=n_c*S*beta_0
# from B_2(167) walk counts and connection to E_4 = Theta_{E_8}
#
# Computes:
#   (1) B_2(167) charpoly -> orbit decomposition (T-3)(T^2+T-1)*Q_b(T)
#   (2) Q_a'(1) = 3 = n_c, Q_b'(1) = 54 = 2*dim J_3(O)
#   (3) Yukawa trace a = Q_a'(1) + 3*Q_b'(1) = 165 = n_c*S*beta_0
#   (4) 240 = a + 75: per-curve decomposition 16 = beta_0 + S
#   (5) Level-exclusivity: which primes p<501 give a(p) = 165?
#   (6) H(p) = 15 primes: cuspidal spectral data
#   (7) E_4 = Theta_{E_8}: coefficients = 240*sigma_3(n), Hecke eigenvalues
#
# TIER: computation-grade.
# 2026-06-29
# =============================================================================

import sys, os
from sage.all import (
    BrandtModule, PolynomialRing, QQ, ZZ, RealField,
    factor, sigma, primes, ModularForms
)

RF = RealField(80)
R = PolynomialRing(QQ, 'T')
T = R.gen()

# ─── output tee ─────────────────────────────────────────────────────────────
OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT_DIR, exist_ok=True)
OUT_PATH = os.path.join(OUT_DIR, "75_connes_yukawa_trace.txt")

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
n_c     = 3       # color number
sigma_1 = 4       # Tr(B)
S       = 5       # coplanar count
Z_B     = 6       # coordination
b_fr    = 7       # frustration
beta_0  = 11      # one-loop coefficient
Z_A     = 12      # icosahedral coordination
N_plus  = 13      # positive-eigenvalue count

print("=" * 72)
print("  CONNES-YUKAWA TRACE a = 165 = n_c * S * beta_0")
print("  from B_2(167) walk counts, E_4 = Theta_{E_8}")
print("=" * 72)

# =========================================================================
# S1  B_2(167): CHARPOLY AND ORBIT DECOMPOSITION
# =========================================================================

print("\nS1. CHARPOLY AND ORBIT DECOMPOSITION")
print("-" * 60)

B = BrandtModule(167).hecke_matrix(2)
N = B.nrows()

cp = R(B.charpoly().list())
Q_a = T**2 + T - 1    # golden polynomial (orbit-a)
eis = T - 3            # Eisenstein factor

assert cp % (eis * Q_a) == 0, "orbit-a does not divide charpoly"
Q_b = cp // (eis * Q_a)

print(f"  H(167) = {N}")
print(f"  charpoly degree = {cp.degree()}")
print(f"  charpoly = (T-3)(T^2+T-1) * Q_b(T)")
print(f"  Q_b(T) degree = {Q_b.degree()}")
print(f"  Decomposition: 1 + 2 + {Q_b.degree()} = {1+2+Q_b.degree()} = H(167)")
print(f"  Q_b(T) = {Q_b}")

# =========================================================================
# S2  DERIVATIVES AT T=1
# =========================================================================

print("\n\nS2. ORBIT POLYNOMIAL DERIVATIVES AT T=1")
print("-" * 60)

Q_a_prime = Q_a.derivative()
Q_b_prime = Q_b.derivative()

qa1 = int(Q_a_prime(1))
qb1 = int(Q_b_prime(1))

print(f"  Q_a(T)  = T^2 + T - 1")
print(f"  Q_a'(T) = {Q_a_prime}")
print(f"  Q_a'(1) = {qa1}")
print(f"  Q_a'(1) == n_c = {n_c}: {qa1 == n_c}")

print(f"\n  Q_b(T)  = degree-{Q_b.degree()} orbit-b polynomial")
print(f"  Q_b'(1) = {qb1}")
print(f"  Q_b'(1) == 54 = 2*27 = 2*dim J_3(O): {qb1 == 54}")

# Verify Q_b'(1) = sigma_1 + sigma_2
sig = {k: int((B**k).trace()) for k in range(1, 5)}
print(f"\n  sigma_1 = Tr(B)   = {sig[1]}")
print(f"  sigma_2 = Tr(B^2) = {sig[2]}")
print(f"  sigma_1 + sigma_2 = {sig[1] + sig[2]}")
print(f"  Q_b'(1) == sigma_1 + sigma_2: {qb1 == sig[1] + sig[2]}")

# Q_b(1) = -47
qb_at_1 = int(Q_b(1))
print(f"\n  Q_b(1) = {qb_at_1}")

# =========================================================================
# S3  FULL CONNES YUKAWA TRACE
# =========================================================================

print("\n\nS3. FULL CONNES YUKAWA TRACE a")
print("-" * 60)

# Connes spectral action:
# a = Tr(k_nu*k_nu + k_e*k_e + 3(k_u*k_u + k_d*k_d))
# Map: lepton Yukawa trace -> Q_a'(1), quark Yukawa trace -> Q_b'(1)
# Factor of 3 = n_c for color

a = qa1 + 3 * qb1

print(f"  a = Tr(k_nu*k_nu + k_e*k_e + 3(k_u*k_u + k_d*k_d))")
print(f"    = Q_a'(1) + 3*Q_b'(1)")
print(f"    = {qa1} + 3*{qb1}")
print(f"    = {qa1} + {3*qb1}")
print(f"    = {a}")

print(f"\n  Factorization:")
print(f"  {a} = {factor(a)}")
print(f"  {a} = n_c * S * beta_0 = {n_c} * {S} * {beta_0} = {n_c*S*beta_0}")
print(f"  MATCH: {a == n_c * S * beta_0}")

assert a == 165
assert a == n_c * S * beta_0

# =========================================================================
# S4  THE 240 = a + 75 DECOMPOSITION (E_8 ROOT SPLIT)
# =========================================================================

print("\n\nS4. E_8 ROOT DECOMPOSITION: 240 = a + 75")
print("-" * 60)

E8_roots = 240
gauge = E8_roots - a
per_curve = E8_roots // N

print(f"  |Phi(E_8)| = {E8_roots}")
print(f"  Yukawa content:  a = {a} = {factor(a)}")
print(f"  Gauge content:   {E8_roots} - {a} = {gauge} = {factor(gauge)}")
print(f"  {gauge} = H(167) * S = {N} * {S} = {N*S}: {gauge == N*S}")

print(f"\n  Per supersingular curve ({N} curves):")
print(f"  {E8_roots}/{N} = {per_curve} E_8 roots per curve")
print(f"  {per_curve} = beta_0 + S = {beta_0} + {S} = {beta_0+S}: {per_curve == beta_0+S}")

print(f"\n  Per-curve split:")
print(f"  Yukawa per curve: a/H(167) = {a}/{N} = {a//N} = beta_0")
print(f"  Gauge per curve:  {gauge}/{N} = {gauge//N} = S")
print(f"  a/H(167) == beta_0: {a // N == beta_0}")
print(f"  (240-a)/H(167) == S: {gauge // N == S}")

# =========================================================================
# S5  LEVEL-EXCLUSIVITY SCAN: YUKAWA TRACE ACROSS PRIMES
# =========================================================================

print("\n\nS5. LEVEL-EXCLUSIVITY: YUKAWA TRACE ACROSS PRIMES p=11..500")
print("-" * 60)

scan_list = [p for p in primes(11, 501)]
golden_results = []
all_results = []

for p in scan_list:
    try:
        Bp = BrandtModule(p).hecke_matrix(2)
    except Exception:
        continue
    Hp = Bp.nrows()
    if Hp < 3:
        continue

    cp_p = R(Bp.charpoly().list())
    has_golden = (cp_p % (eis * Q_a) == 0)

    sig3_p = int((Bp**3).trace())

    if has_golden:
        Qb_p = cp_p // (eis * Q_a)
        qb1_p = int(Qb_p.derivative()(1))
        a_p = qa1 + 3 * qb1_p    # Q_a'(1) = 3 always
        golden_results.append({
            'p': p, 'H': Hp, 'qb1p': qb1_p, 'a': a_p, 'sig3': sig3_p
        })

    # Full cuspidal derivative (for all primes)
    if cp_p % eis == 0:
        cusp_p = cp_p // eis
        cd1_p = int(cusp_p.derivative()(1))
    else:
        cd1_p = None

    all_results.append({
        'p': p, 'H': Hp, 'golden': has_golden,
        'cd1': cd1_p, 'sig3': sig3_p
    })

print(f"  Scanned {len(all_results)} primes, {scan_list[0]}..{scan_list[-1]}")

# Golden-factor primes
print(f"\n  Primes whose charpoly contains the golden factor T^2+T-1:")
if golden_results:
    hdr_match = '='+str(n_c*S*beta_0)+'?'
    print(f"  {'p':>5}  {'H':>3}  {'Q_b1p':>6}  {'a(p)':>6}  {hdr_match:>6}")
    for r in golden_results:
        mark = "YES" if r['a'] == 165 else "no"
        print(f"  {r['p']:>5}  {r['H']:>3}  {r['qb1p']:>6}  {r['a']:>6}  {mark:>6}")
else:
    print(f"  (none found in range)")

a165 = [r['p'] for r in golden_results if r['a'] == 165]
qb54 = [r['p'] for r in golden_results if r['qb1p'] == 54]

print(f"\n  Q_b'(1) = 54 at primes: {qb54}")
print(f"  a(p) = 165 at primes:   {a165}")

if len(a165) == 1 and a165[0] == 167:
    print(f"  a(p) = 165 UNIQUE to p=167  [CONFIRMED]")
if len(qb54) == 1 and qb54[0] == 167:
    print(f"  Q_b'(1) = 54 UNIQUE to p=167  [CONFIRMED]")

# =========================================================================
# S6  H(p) = 15 PRIMES: CUSPIDAL SPECTRAL DATA
# =========================================================================

print("\n\nS6. PRIMES WITH H(p) = 15")
print("-" * 60)

h15 = [r for r in all_results if r['H'] == 15]
print(f"  Count: {len(h15)}")
if h15:
    print(f"\n  {'p':>5}  {'golden':>7}  {'C_cusp_d1':>10}  {'sig3':>6}")
    for r in h15:
        g = "Y" if r['golden'] else "N"
        cd = str(r['cd1']) if r['cd1'] is not None else "---"
        print(f"  {r['p']:>5}  {g:>7}  {cd:>10}  {r['sig3']:>6}")

# Primes with H(p) in {13..17}
print(f"\n  Primes with H(p) in {{13,14,15,16,17}}:")
h_near = [r for r in all_results if 13 <= r['H'] <= 17]
if h_near:
    print(f"  {'p':>5}  {'H':>3}  {'golden':>7}  {'C_cusp_d1':>10}  {'sig3':>6}")
    for r in h_near:
        g = "Y" if r['golden'] else "N"
        cd = str(r['cd1']) if r['cd1'] is not None else "---"
        print(f"  {r['p']:>5}  {r['H']:>3}  {g:>7}  {cd:>10}  {r['sig3']:>6}")

# =========================================================================
# S7  FULL a(p) FOR ALL PRIMES (generalized: a = C_cusp'(1) when no golden)
# =========================================================================

print("\n\nS7. CUSPIDAL DERIVATIVE C'(1) ACROSS PRIMES")
print("-" * 60)

# For primes without the golden factor, report the full cuspidal derivative
# This is the "generalized Yukawa trace" at each level
cd1_vals = {}
for r in all_results:
    if r['cd1'] is not None:
        v = r['cd1']
        if v not in cd1_vals:
            cd1_vals[v] = []
        cd1_vals[v].append(r['p'])

# Which cuspidal derivatives appear?
# The 167 cuspidal derivative: C = Q_a * Q_b, so
# C'(1) = Q_a'(1)*Q_b(1) + Q_a(1)*Q_b'(1) = 3*(-47) + 1*54 = -87
cusp_167 = Q_a * Q_b
cd1_167 = int(cusp_167.derivative()(1))
print(f"  At p=167:")
print(f"  C_cusp = Q_a * Q_b, degree {cusp_167.degree()}")
print(f"  C_cusp'(1) = Q_a'(1)*Q_b(1) + Q_a(1)*Q_b'(1)")
print(f"             = {qa1}*{qb_at_1} + {int(Q_a(1))}*{qb1}")
print(f"             = {qa1*qb_at_1} + {int(Q_a(1))*qb1}")
print(f"             = {cd1_167}")

cd87 = cd1_vals.get(cd1_167, [])
print(f"\n  C_cusp'(1) = {cd1_167} at primes: {cd87}")

# Distribution of C_cusp'(1)
from collections import Counter
cd_counter = Counter(r['cd1'] for r in all_results if r['cd1'] is not None)
print(f"\n  C_cusp'(1) distribution (top 15):")
print(f"  {'value':>8}  {'count':>5}  primes")
for val, cnt in cd_counter.most_common(15):
    examples = cd1_vals[val][:4]
    suffix = "..." if len(cd1_vals[val]) > 4 else ""
    print(f"  {val:>8}  {cnt:>5}  {examples}{suffix}")

# =========================================================================
# S8  E_4 = THETA_{E_8}: FOURIER COEFFICIENTS AND SIGMA_3(q)
# =========================================================================

print("\n\nS8. E_4 = THETA_{E_8}: FOURIER COEFFICIENTS")
print("-" * 60)

# Weight-4 modular forms for SL_2(Z): 1-dimensional, spanned by E_4
M4 = ModularForms(1, 4)
dim_M4 = M4.dimension()
print(f"  dim M_4(SL_2(Z)) = {dim_M4}")
print(f"  => E_4 is the UNIQUE normalized weight-4 form for SL_2(Z)")
print(f"  => Theta_{{E_8}} (weight 4, constant term 1) = E_4 by uniqueness")

E4 = M4.basis()[0]
E4q = E4.q_expansion(20)
print(f"\n  E_4(q) = {E4q}")

# Verify: coefficient of q^n = 240 * sigma_3(n)
print(f"\n  Verification: a_n(E_4) = 240 * sigma_3(n)")
hdr_exp = str(E8_roots)+'*s3(n)'
print(f"  {'n':>3}  {'a_n':>8}  {hdr_exp:>10}  {'s3(n)':>6}  match")
all_e4_ok = True
for n in range(1, 16):
    an = int(E4q[n])
    s3n = int(sigma(n, 3))
    expected = 240 * s3n
    ok = (an == expected)
    if not ok:
        all_e4_ok = False
    print(f"  {n:>3}  {an:>8}  {expected:>10}  {s3n:>6}  {'OK' if ok else 'FAIL'}")

# E_8 vectors by norm shell
print(f"\n  E_8 vectors of norm 2n (= 240 * sigma_3(n)):")
print(f"  {'n':>3}  {'#vectors':>10}")
for n in range(1, 11):
    count = 240 * int(sigma(n, 3))
    print(f"  {n:>3}  {count:>10}")

# sigma_3(q) for small primes: these are Hecke eigenvalues of E_4
print(f"\n  sigma_3(q) for small primes (Hecke eigenvalues of E_4 at T_q):")
print(f"  {'q':>3}  {'sigma_3(q)':>12}  {'factored':>20}")
for q in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
    s3q = int(sigma(q, 3))
    print(f"  {q:>3}  {s3q:>12}  {str(factor(s3q)):>20}")

# The key per-curve link: 240/H(167) = 16 = beta_0 + S
print(f"\n  Per-curve link:")
print(f"  240 * sigma_3(1) = 240 * 1 = 240 = |Phi(E_8)| (first shell)")
print(f"  240 / H(167) = 240 / {N} = {240//N} = beta_0 + S = {beta_0}+{S}")
print(f"  sigma_3(2) = {int(sigma(2,3))} = sigma_1(2)^2 = {int(sigma(2,1))}^2 = {int(sigma(2,1))**2}")

# =========================================================================
# S9  WEIGHT-2 vs WEIGHT-4 EIGENVALUE COMPARISON
# =========================================================================

print("\n\nS9. WEIGHT-2 vs WEIGHT-4 EISENSTEIN EIGENVALUES")
print("-" * 60)

# Weight-2 Eisenstein: T_n eigenvalue = sigma_1(n) = sum of divisors of n
# Weight-4 Eisenstein: T_n eigenvalue = sigma_3(n) = sum of cubes of divisors
# The Brandt matrix B_2(p) encodes weight-2 Hecke operators
# E_4 = Theta_{E_8} is weight-4

print(f"  {'n':>3}  {'sigma_1(n)':>11}  {'sigma_3(n)':>11}  {'ratio':>8}")
for n in range(1, 16):
    s1 = int(sigma(n, 1))
    s3 = int(sigma(n, 3))
    ratio = RF(s3) / RF(s1)
    print(f"  {n:>3}  {s1:>11}  {s3:>11}  {float(ratio):>8.2f}")

print(f"\n  At n=2: sigma_1(2) = {int(sigma(2,1))} = Eisenstein eigenvalue of B_2(p)")
print(f"          sigma_3(2) = {int(sigma(2,3))} = Hecke eigenvalue of E_4 at T_2")
print(f"          sigma_3(2) = sigma_1(2)^2: {int(sigma(2,3)) == int(sigma(2,1))**2}")

# =========================================================================
# S10  SUMMARY
# =========================================================================

print(f"\n\n{'=' * 72}")
print(f"  SUMMARY")
print(f"{'=' * 72}")

tests = [
    ("Q_a'(1) = 3 = n_c",
     qa1 == n_c),
    ("Q_b'(1) = 54 = 2*27 = 2*dim J_3(O)",
     qb1 == 54),
    ("Q_b'(1) = sigma_1 + sigma_2 = 4 + 50",
     qb1 == sig[1] + sig[2]),
    ("a = Q_a'(1) + 3*Q_b'(1) = 3 + 162 = 165",
     a == 165),
    ("a = n_c * S * beta_0 = 3*5*11",
     a == n_c * S * beta_0),
    ("240 - a = 75 = H(167)*S = 15*5",
     E8_roots - a == N * S),
    ("240/H(167) = 16 = beta_0 + S = 11+5",
     per_curve == beta_0 + S),
    ("a/H(167) = 11 = beta_0 (Yukawa per curve)",
     a // N == beta_0),
    ("Q_b'(1) = 54 unique to p=167 (p<501)",
     len(qb54) == 1 and qb54[0] == 167),
    ("a(p) = 165 unique to p=167 (p<501)",
     len(a165) == 1 and a165[0] == 167),
    ("E_4 coefficients = 240*sigma_3(n) (n=1..15)",
     all_e4_ok),
    ("dim M_4(SL_2(Z)) = 1 (E_4 = Theta_{E_8} by uniqueness)",
     dim_M4 == 1),
]

n_pass = sum(1 for _, p in tests if p)
print()
for name, passed in tests:
    print(f"  [{'PASS' if passed else 'FAIL'}] {name}")
print(f"\n  TESTS: {n_pass}/{len(tests)}")
print(f"{'=' * 72}")

tee.close()
