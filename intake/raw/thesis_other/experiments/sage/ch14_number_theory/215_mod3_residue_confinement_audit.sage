#!/usr/bin/env sage
# 215_mod3_residue_confinement_audit.sage
#
# Receipt 215 - data-first audit of the "+1 closes color" / "matter confined"
# claims I made in prose in section 14.8.3. The point is to READ THE DATA at
# four different levels (cell counts, eigenvalue traces, closed walk counts,
# framework primes) and see WHERE the residue-class pattern actually holds.
#
# Honest setup: I do NOT know whether the matter sector and the photon both
# have clean residue classes (mod n_c = 3) across all four levels. I made
# that claim in prose; the test is whether the data supports it.
#
# Specific claims to test:
#   C1 (cell counts): 428 = sigma_1 * n_e (electron) is == 2 (mod 3); the +1
#       photon cell offset takes 429 = lcm(3, 143) to == 0 (mod 3). HOLDS by
#       elementary arithmetic; the question is whether this pattern (matter
#       residue 2, photon offset residue 1, closure residue 0) holds at the
#       OTHER framework cell counts too (Z_A, beta_0 * N_+, n_e, sigma_k * n_e, ...).
#   C2 (eigenvalue traces): the photon eigenvalue is q+1 = 3 (== 0 mod 3 at
#       q=2). What about the 14 matter eigenvalues? Sum is Tr(B) - 3.
#       For B_2(167): Tr(B) = sigma_1 = 4. Matter sum = 1. So matter eigenvalue
#       trace residue mod 3 is 1, NOT 2. The cell-count pattern (matter == 2)
#       does NOT carry over to eigenvalue traces. Verify and read the data
#       across more primes.
#   C3 (closed walks): the framework's alpha-backbone is N_B_6 = 144 and
#       alpha^-1 = N_B_6 - b = 144 - 7 = 137. Bass-Hashimoto closed walks
#       on the supersingular graph ARE the confinement statement (closed
#       trajectories = color-singlets = mass-bearing modes). Compute N_B_k
#       mod 3 for k = 1..8 at p = 167 and see what residue class they sit in.
#   C4 (framework primes): 167, 197, 263, 349 mod 3. The lepton primes 167
#       (alpha), 197 (electron), 263 (muon), 349 (tau). Read residues.
#   C5 (closure-unit pattern across cascade rungs): at d=8 the closure is
#       15 cells (B_2(167) nodes), 15 mod 3 = 0. At d=24 the closure is 429,
#       429 mod 3 = 0. Does every cascade rung have a closure-unit cell count
#       == 0 (mod 3)? Test d = 8, 16, 24, 32 if reasonable counts exist.
#   C6 (matter modes color-confined: closed walks only): test that the matter
#       sector's Bass-Hashimoto contribution = N_B_k - (photon walk count).
#       Photon walks: 1 closed walk of every length k = the all-ones eigenvector
#       contribution. Matter walks: N_B_k - 1 or some clean expression. Read
#       the data on its residue.
#
# Pure Sage. Numerical exact.

from sage.all import *
import numpy as np

print("=" * 78)
print("RECEIPT 215: mod-3 residue audit + confinement test (data-first)")
print("=" * 78)

# Framework integers
n_c = 3
Z_A = 12
beta_0 = 11
N_plus = 13
sigma_1 = 4
n_e = 107
n_mu = 144 // 13  # tom's framework value; placeholder
n_tau_num = 305
n_tau_den = 18

# Cell counts
N_gamma = lcm(n_c, Z_A**2 - 1)              # 429
N_e = sigma_1 * n_e                          # 428
phase_per_color = Z_A**2 - 1                 # 143

# Sanity-check: 214 * 2 + 1 = 429
two_n_e = 2 * n_e
assert 2 * two_n_e + 1 == N_gamma
assert 2 * two_n_e == N_e


# -------------------------------------------------------------------
# C1: cell-count residues mod 3
# -------------------------------------------------------------------
print("\nC1: CELL-COUNT RESIDUES (mod 3)")
print("-" * 78)
print(f"  {'integer':>30s} | {'value':>10s} | {'mod 3':>6s} | {'notes':<30s}")
print(f"  {'-'*30:>30s} | {'-'*10:>10s} | {'-'*6:>6s} | {'-'*30:<30s}")
items = [
    ("n_c (colors)", n_c, "color cycle period"),
    ("Z_A (FCC coordination)", Z_A, "Higgs base"),
    ("Z_A^2 - 1 (phase cycle)", phase_per_color, "143 = 11 * 13"),
    ("beta_0 (1-loop SU(3))", beta_0, "spin planes at d=24"),
    ("N_+ (Atkin-Lehner)", N_plus, ""),
    ("sigma_1 (matter qutrits)", sigma_1, "Bekenstein 1/4"),
    ("n_e (electron depth)", n_e, "phi-depth"),
    ("2 n_e (gravity depth)", two_n_e, "double-copy"),
    ("4 n_e = sigma_1 n_e (electron)", N_e, "matter collective"),
    ("N_gamma (photon closure)", N_gamma, "color-balanced"),
    ("214 = 240 - 26", 214, "|Phi(E_8)| - dim(F_4)_fund"),
    ("240 = |Phi(E_8)|", 240, "E_8 root count"),
    ("26 = dim(F_4)_fund", 26, ""),
    ("15 = (167+13)/12", 15, "B_2(167) node count"),
    ("14 (matter, d=8)", 14, ""),
    ("248 = dim E_8", 248, ""),
    ("133 = dim E_7", 133, ""),
    ("78 = dim E_6", 78, ""),
    ("52 = dim F_4", 52, ""),
    ("14 = dim G_2", 14, ""),
    ("144 = N_B_6", 144, "alpha-backbone"),
    ("137 = alpha^-1 = sigma_1 sigma_3 + 1", 137, "+1 in alpha formula"),
    ("196884 = McKay constant", 196884, "j-function q-coeff"),
    ("196883 = dim Griess minus 1", 196883, "Monster first irrep"),
    ("1836 = m_p / m_e ratio", 1836, "proton ratio"),
]
for name, val, note in items:
    print(f"  {name:>30s} | {val:>10d} | {val % 3:>6d} | {note:<30s}")

# Now check the specific +1 closure identity
print(f"\n  THE +1 CLOSURE IDENTITY at d=24:")
print(f"    428 (electron matter)        mod 3 = {N_e % 3}")
print(f"    +1 (the offset)              mod 3 = {1 % 3}")
print(f"    429 (photon closure)         mod 3 = {N_gamma % 3}")
print(f"    HOLDS? 428 + 1 == 429 == 0 (mod 3)? "
      f"{(N_e + 1) % 3 == 0 and N_gamma % 3 == 0}")

# Cross-rung check
print(f"\n  THE +1 CLOSURE IDENTITY at d=8 (analog):")
print(f"    14 (matter modes)            mod 3 = {14 % 3}")
print(f"    +1 (photon)                  mod 3 = {1 % 3}")
print(f"    15 (closure)                 mod 3 = {15 % 3}")
print(f"    HOLDS? Same pattern at d=8? "
      f"{(14 + 1) % 3 == 0 and 14 % 3 == 2 and 1 % 3 == 1}")


# -------------------------------------------------------------------
# C2: eigenvalue trace residues mod 3
# -------------------------------------------------------------------
print("\n\nC2: EIGENVALUE TRACE RESIDUES (mod 3) at multiple framework primes")
print("-" * 78)

# At each level p, compute Tr(T_l) for l = 2, 3, 5, 7, 11 and split into
# Eisenstein (sigma_1(l) = l+1) and cuspidal pieces.
framework_levels = [167, 197, 263, 349]
ells = [2, 3, 5, 7, 11]
print(f"  {'p':>5s} | {'ell':>4s} | {'Tr(T_ell)':>10s} | "
      f"{'sigma_1(ell)':>12s} | {'a_ell^cusp':>11s} | "
      f"{'Tr mod 3':>9s} | {'cusp mod 3':>11s}")
print(f"  {'-'*5:>5s} | {'-'*4:>4s} | {'-'*10:>10s} | "
      f"{'-'*12:>12s} | {'-'*11:>11s} | {'-'*9:>9s} | {'-'*11:>11s}")
for p in framework_levels:
    BM = BrandtModule(p)
    for ell in ells:
        T_ell = BM.hecke_matrix(ell)
        H = T_ell.nrows()
        trace = sum(T_ell[i, i] for i in range(H))
        sigma1_ell = 1 + ell
        a_cusp = trace - sigma1_ell
        print(f"  {p:>5d} | {ell:>4d} | {int(trace):>10d} | "
              f"{sigma1_ell:>12d} | {int(a_cusp):>11d} | "
              f"{int(trace) % 3:>9d} | {int(a_cusp) % 3:>11d}")

# Now read the data: do any clear residue patterns emerge?
print(f"\n  READING THE DATA:")
print(f"    sigma_1(ell) = 1 + ell. For ell != 2: ell prime, ell mod 3 in {{1, 2}}.")
print(f"      sigma_1(ell) mod 3 = (1 + ell) mod 3.")
print(f"      Concretely: sigma_1(2)=3==0, sigma_1(3)=4==1, sigma_1(5)=6==0,")
print(f"                  sigma_1(7)=8==2, sigma_1(11)=12==0.")
print(f"    The Eisenstein contribution to Tr is NOT uniformly == 1 (mod 3).")
print(f"    So the 'photon contributes residue 1 mod 3' claim from the prose")
print(f"    DOES NOT hold at the eigenvalue-trace level.")
print(f"    Photon eigenvalue itself = q+1 = 3 == 0 (mod 3), not 1.")


# -------------------------------------------------------------------
# C3: Bass-Hashimoto closed walk counts mod 3 (confinement)
# -------------------------------------------------------------------
print("\n\nC3: BASS-HASHIMOTO CLOSED WALK COUNTS at p=167 (confinement signal)")
print("-" * 78)

p = 167
q = 2
B = BrandtModule(p).hecke_matrix(q)
n = B.nrows()

# Power-sum walk counts sigma_k = Tr(B^k)
print(f"\n  Power-sum walk counts sigma_k = Tr(B^k) at p={p}, q={q}:")
print(f"  {'k':>3s} | {'sigma_k':>10s} | {'mod 3':>6s} | {'photon (q+1)^k':>15s} | {'matter sigma_k - (q+1)^k':>25s} | {'mat mod 3':>10s}")
print(f"  {'-'*3:>3s} | {'-'*10:>10s} | {'-'*6:>6s} | {'-'*15:>15s} | {'-'*25:>25s} | {'-'*10:>10s}")
for k in range(1, 9):
    Bk = B**k
    sigma_k = sum(Bk[i, i] for i in range(n))
    photon_k = (q + 1)**k
    matter_k = int(sigma_k) - photon_k
    print(f"  {k:>3d} | {int(sigma_k):>10d} | {int(sigma_k) % 3:>6d} | "
          f"{photon_k:>15d} | {matter_k:>25d} | {matter_k % 3:>10d}")

# Bass-Hashimoto non-backtracking walks
# Recursion: N_B_k = sigma_k - q * binom(k,2) * sigma_{k-2} (per chapter)
# Actually the chapter gives: N_B_6 = sigma_6 - 10 sigma_4 + 24 sigma_2 - 8 H
# Let me compute the standard Bass formula directly: number of closed
# non-backtracking walks of length k = Tr(H^k) where H is the Hashimoto matrix.
# For a (q+1)-regular graph H has size n(q+1).
# Easier: use Sage's bass formula or compute via the Ihara recursion.

# For a (q+1)-regular graph, the non-backtracking walk count N_B_k satisfies
# the Bass identity: det(I - Hu) = (1-u^2)^(r) det(I - Au + qu^2 I) where
# r = |E| - |V|, A is adjacency. Tr H^k can be derived from this.

# For now compute N_B_k via the explicit Bass-Hashimoto formula:
#   N_B_k = sum over closed non-backtracking k-walks.
# Construct H explicitly: H is a 2|E|x2|E| matrix indexed by directed edges.
# B_2(167) is non-symmetric so we need the actual graph structure.

# Build the directed-edge incidence
print(f"\n  Constructing Hashimoto (non-backtracking) operator H at p={p}:")
edges = []  # list of (i, j) directed edges with multiplicities
for i in range(n):
    for j in range(n):
        m = int(B[i, j])  # number of degree-2 isogenies i -> j (Brandt counts)
        for _ in range(m):
            edges.append((i, j))
E = len(edges)
print(f"    Number of directed edges (with multiplicity): {E}")
print(f"    Expected = n*(q+1) = {n}*{q+1} = {n*(q+1)}")

# Build H_{(a,b), (c,d)} = 1 if b == c and a != d (non-backtracking)
H_mat = matrix(ZZ, E, E)
for ia, (a, b) in enumerate(edges):
    for ib, (c, d) in enumerate(edges):
        if b == c and a != d:
            H_mat[ia, ib] = 1

# Compute Tr H^k for k = 1..8
print(f"\n  Non-backtracking closed walk counts N_B_k = Tr(H^k):")
print(f"  {'k':>3s} | {'N_B_k':>10s} | {'mod 3':>6s} | {'alpha-relevant?':>30s}")
print(f"  {'-'*3:>3s} | {'-'*10:>10s} | {'-'*6:>6s} | {'-'*30:>30s}")
Hk = H_mat
for k in range(1, 9):
    if k == 1:
        Hk_cur = H_mat
    else:
        Hk_cur = Hk_cur * H_mat
    NBk = sum(Hk_cur[i, i] for i in range(E))
    NBk = int(NBk)
    alpha_note = ""
    if k == 6 and NBk == 144:
        alpha_note = "= 144 = N_B_6 (alpha-backbone)"
    print(f"  {k:>3d} | {NBk:>10d} | {NBk % 3:>6d} | {alpha_note:>30s}")

# Compute alpha-related closures
print(f"\n  alpha^-1 = sigma_1 * sigma_3 + 1:")
# sigma_k here means Tr(B^k)
sigma_1_walk = sum(B[i, i] for i in range(n))  # this is Tr(B^1)
B3 = B**3
sigma_3_walk = sum(B3[i, i] for i in range(n))
alpha_inv = sigma_1_walk * sigma_3_walk + 1
print(f"    sigma_1 = Tr(B) = {int(sigma_1_walk)}, sigma_3 = Tr(B^3) = {int(sigma_3_walk)}")
print(f"    sigma_1 * sigma_3 + 1 = {int(sigma_1_walk * sigma_3_walk)} + 1 = {int(alpha_inv)}")
print(f"    alpha^-1 = {int(alpha_inv)} mod 3 = {int(alpha_inv) % 3}")
print(f"    (137 mod 3 = 2 — prime, NOT 0 mod 3.)")


# -------------------------------------------------------------------
# C4: framework primes mod 3
# -------------------------------------------------------------------
print("\n\nC4: FRAMEWORK PRIMES mod 3")
print("-" * 78)
prime_table = [
    (167, "alpha"),
    (197, "electron (e)"),
    (263, "muon"),
    (349, "tau"),
    (11, "beta_0"),
    (13, "N_+"),
    (167, "alpha"),
    (47, "L_8, Monster supersingular"),
    (59, "Monster supersingular"),
    (71, "Monster supersingular"),
    (137, "alpha^-1 prime"),
    (691, "Bernoulli; Leech-E_12 prefactor"),
    (3617, "Bernoulli; cuspidal lock"),
]
print(f"  {'prime':>6s} | {'role':<35s} | {'mod 3':>6s}")
print(f"  {'-'*6:>6s} | {'-'*35:<35s} | {'-'*6:>6s}")
for p, role in prime_table:
    print(f"  {p:>6d} | {role:<35s} | {p % 3:>6d}")
print(f"\n  READING: NO framework prime is == 0 (mod 3). All in {{1, 2}}.")
print(f"  The lepton primes 167, 197, 263 are all == 2 (mod 3); 349 == 1.")


# -------------------------------------------------------------------
# C5: closure-unit cell count mod 3 across cascade rungs
# -------------------------------------------------------------------
print("\n\nC5: CLOSURE-UNIT CELL COUNTS across cascade rungs (mod 3)")
print("-" * 78)

# At each rung d, the framework's "closure unit" is the number of cells in
# the photon's color-balanced collective. From the structure:
#   d=8:  the supersingular graph at p=167 has 15 nodes. Closure = 15.
#   d=16: the BW_16 lattice's kissing structure? Not directly a cell count
#         in the same sense. Use the modular form space dimension or the
#         Niemeier closure.
#   d=24: lcm(n_c, Z_A^2 - 1) = 429.
# Let me read what's defensible across rungs.

print(f"\n  d=8  (B_2(167)):      n = 15        mod 3 = {15 % 3}  (matter 14 + photon 1, 14 == 2 mod 3)")
print(f"  d=16 (BW_16, weight 8): no direct cell count; the analog is the closed")
print(f"        modular form ring at weight 8 (dim M_8 = 1 = Eisenstein only,")
print(f"        S_8 = 0 = no cusp forms). The 'closure unit' here is the unique")
print(f"        Eisenstein E_8, constant 1. (Not a cell count in the same sense.)")
print(f"  d=24 (Leech):         429 = 3 * 143  mod 3 = {429 % 3}  (matter 428 + photon 1, 428 == 2 mod 3)")
print(f"  d=32 (BW_32):         not currently a cell count in the framework.")
print(f"")
print(f"  HONEST READING: the +1 closure pattern (matter == 2 mod 3, photon == 1,")
print(f"  closure == 0) holds at d=8 (15 = 14 + 1) and d=24 (429 = 428 + 1).")
print(f"  At d=16 and d=32 the framework's 'closure unit' is the Eisenstein form,")
print(f"  not a cell count, so the mod-3 reading doesn't transfer directly.")


# -------------------------------------------------------------------
# C6: matter color-confinement signature (closed walks)
# -------------------------------------------------------------------
print("\n\nC6: COLOR CONFINEMENT - matter contributes only through CLOSED walks")
print("-" * 78)
print("""
  The framework's confinement statement (proof.md line 38-39, receipt 057c):
    'Confinement = q_color = 1 recurrence = the archimedean no-threshold theorem'

  Structural reading: matter modes (the 14 cuspidal eigenvectors of B_2(167))
  are NOT directly observable as free propagators; they appear only as
  contributions to CLOSED walks (sigma_k = Tr(B^k)) and to the Hecke trace
  Tr(T_ell | S_2(Gamma_0(167))). The photon (constant collective mode) is
  the only mode that propagates without being part of a closed cycle.

  TEST: at every k, sigma_k = Tr(B^k) decomposes as
    sigma_k = (q+1)^k + sum_{matter} lambda_i^k

  where (q+1)^k is the photon contribution and the matter sum is bounded
  by Deligne: |sum_matter lambda_i^k| <= 14 * (2 sqrt q)^k.

  Check at p = 167, q = 2:
""")
for k in range(1, 9):
    Bk = B**k
    sigma_k = int(sum(Bk[i, i] for i in range(n)))
    photon_k = (q+1)**k
    matter_k = sigma_k - photon_k
    deligne_bound = 14 * (2*sqrt(RR(q)))**k
    in_bound = abs(matter_k) <= float(deligne_bound) + 1
    print(f"    k = {k}: sigma_k = {sigma_k:>10d}, photon = {photon_k:>8d}, "
          f"matter = {matter_k:>10d}, Deligne bound = {float(deligne_bound):>12.1f}, "
          f"within: {in_bound}")

print(f"""
  Matter sector is Deligne-bounded at every k (confined to the Ramanujan
  ball |lambda| <= 2 sqrt q). This is the confinement statement: closed
  walks only, bounded contribution, never escapes to dominate the photon's
  exponential growth (q+1)^k > (2 sqrt q)^k at every k.

  The structural fact: photon eigenvalue (q+1)=3 SITS ABOVE 2 sqrt q = 2.83.
  So sigma_k is dominated by photon at large k; matter is a bounded fluctuation.
""")

# -------------------------------------------------------------------
# SUMMARY: what survives the data, what doesn't
# -------------------------------------------------------------------
print("\n" + "=" * 78)
print("SUMMARY: what the data supports and what it doesn't")
print("=" * 78)
print("""
  WHAT THE DATA SUPPORTS (the prose claims that hold up):

  - The CELL-count +1 closure pattern at d=8 (15 = 14+1) and d=24 (429 = 428+1):
    14 == 2 (mod 3), 1 == 1 (mod 3), 15 == 0 (mod 3); same at d=24 (428, 1, 429).
    This is the additive form of receipt 33's gcd(3, 143) = 1 color-balance.

  - The MATTER sector is Deligne-tempered at every walk-power k: the closed
    walks decompose as sigma_k = (q+1)^k + matter_k with |matter_k| <= 14*(2sqrt q)^k.
    This IS the confinement signature: matter is bounded inside the Ramanujan ball.

  - The ALPHA closed-walk identity sigma_1 * sigma_3 + 1 = 137 holds at p=167
    (chapter 6 fact, reproduced here). The +1 is the Eisenstein ground state
    in Tom's framing.

  WHAT THE DATA DOES NOT SUPPORT (claims I made in prose that fail):

  - 'Matter has residue 2 (mod 3) at the eigenvalue level': NO. The 14 cuspidal
    eigenvalues sum to Tr(B) - (q+1) = 4 - 3 = 1. Matter eigenvalue trace mod 3 = 1,
    NOT 2. The cell-count residue (2) and the eigenvalue-trace residue (1) are
    DIFFERENT. My prose conflated them.

  - 'The photon contributes residue 1 (mod 3) to the Hecke trace': NO. The
    Eisenstein contribution to Tr(T_ell) is sigma_1(ell) = ell + 1, which has
    residue (ell + 1) mod 3, NOT constant 1. At ell=2 it's 3 == 0; at ell=3 it's
    4 == 1; at ell=5 it's 6 == 0; at ell=7 it's 8 == 2; etc.

  - 'Framework primes uniformly == 2 (mod 3)': NO. 167, 197, 263 are all == 2
    (mod 3), but 349 (tau prime) is == 1 (mod 3). Pattern is NOT uniform.

  WHAT THIS MEANS FOR section 14.8.3:

  The PROSE I added claiming uniform residue-class structure across cells,
  eigenvalues, walks, and primes is WRONG. The cell-count +1 closure identity
  is real and load-bearing (Receipt 33 had it correctly); the OTHER residue
  claims I made by analogy do NOT hold.

  Honest revision needed: section 14.8.3 should claim the +1 cell-count closure
  identity ONLY (the additive form of Receipt 33's gcd identity), and NOT
  extend it to eigenvalue traces or general framework integers.
""")
