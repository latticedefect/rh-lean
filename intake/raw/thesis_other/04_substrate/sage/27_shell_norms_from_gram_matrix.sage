# =============================================================================
# 27_shell_norms_from_gram_matrix.sage
# Gap B: Prove the shell norms σ₁ and σ₁φ² from R^T R
#
# THE COMPUTATION:
#   1. Build R^T R (the 8×8 Gram matrix of the rotation)
#   2. Compute its eigenvalues
#   3. Show the eigenvalues are {σ₁, σ₁φ²} (with multiplicities)
#   4. This PROVES the two-shell structure: any E8 root projected through R
#      must land at one of these two norms, determined by which eigenspace
#      of R^T R it lives in
#   5. Identify the eigenspaces with the H4 and φH4 sectors
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

K.<phi_a> = NumberField(x^2 - x - 1)
phi_f = float((1 + sqrt(5))/2)

print("=" * 72)
print(" SHELL NORMS FROM THE GRAM MATRIX R^T R")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. THE ROTATION MATRIX AND ITS GRAM MATRIX
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 THE ROTATION MATRIX R (4×8):")

R = matrix(K, [
    [1, phi_a, 0, -1, phi_a, 0, 0, 0],
    [phi_a, 0, 1, phi_a, 0, -1, 0, 0],
    [0, 1, phi_a, 0, -1, phi_a, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_a^2, 1/phi_a],
])

print(f"  R is 4×8 over Q(phi)")

# R^T R is 8×8 — the Gram matrix
G = R.transpose() * R
print(f"\n  R^T R is {G.nrows()}×{G.ncols()}")

# Print the Gram matrix
print(f"\n  R^T R =")
for i in range(8):
    row = "    ["
    for j in range(8):
        v = G[i,j]
        coeffs = v.list()
        a = coeffs[0]
        b_c = coeffs[1] if len(coeffs) > 1 else 0
        if b_c == 0:
            row += f" {a:>5s}" if isinstance(a, str) else f" {int(a):>5d}"
        else:
            row += f" {a}+{b_c}p"
    row += " ]"
    print(row)

# ═══════════════════════════════════════════════════════════════════════
# 2. EIGENVALUES OF R^T R
# ═══════════════════════════════════════════════════════════════════════
print(f"\n§2 EIGENVALUES OF R^T R:")

charpoly_G = G.charpoly()
print(f"  Characteristic polynomial: {charpoly_G}")

# Factor over Q(phi)
factors = charpoly_G.factor()
print(f"  Factored: {factors}")

# Eigenvalues
eigs = G.eigenvalues()
print(f"\n  Eigenvalues (in Q(phi)):")

# Group by value
from collections import Counter
eig_counts = Counter()
for e in eigs:
    eig_counts[e] += 1

for eigval, mult in sorted(eig_counts.items(), key=lambda x: float(x[0].list()[0] + (x[0].list()[1] if len(x[0].list()) > 1 else 0) * phi_f)):
    coeffs = eigval.list()
    a = coeffs[0]
    b = coeffs[1] if len(coeffs) > 1 else 0
    numerical = float(a + b * phi_f)
    print(f"    {a} + {b}·phi = {numerical:.6f}  (multiplicity {mult})")

    # Framework identification
    if a == 0 and b == 0:
        print(f"      = 0 (kernel)")
    elif a == 4 and b == 0:
        print(f"      = 4 = sigma1  ★ SHELL 1 NORM")
    elif a == 4 and b == 4:
        print(f"      = 4 + 4phi = 4phi^2 = sigma1 * phi^2  ★ SHELL 2 NORM")
    elif numerical > 0:
        if abs(numerical - 4) < 0.01:
            print(f"      = sigma1 = 4  ★ SHELL 1 NORM")
        elif abs(numerical - 4*phi_f**2) < 0.01:
            print(f"      = sigma1 * phi^2  ★ SHELL 2 NORM")

# ═══════════════════════════════════════════════════════════════════════
# 3. THE EIGENSPACE DECOMPOSITION
# ═══════════════════════════════════════════════════════════════════════
print(f"\n§3 EIGENSPACE DECOMPOSITION:")

# Get eigenvectors
eigendata = G.eigenvectors_right()
for eigval, eigvecs, mult in eigendata:
    coeffs = eigval.list()
    a = coeffs[0]
    b = coeffs[1] if len(coeffs) > 1 else 0
    numerical = float(a + b * phi_f)
    print(f"\n  Eigenvalue {a} + {b}·phi = {numerical:.4f} (multiplicity {mult}):")
    for v in eigvecs:
        # Describe the eigenvector
        print(f"    eigenvector: {v}")

# ═══════════════════════════════════════════════════════════════════════
# 4. VERIFY: SHELL NORMS ARE FORCED BY R^T R
# ═══════════════════════════════════════════════════════════════════════
print(f"\n§4 VERIFICATION — SHELL NORMS ARE FORCED:")

# For any vector v in R^8, |Rv|^2 = v^T (R^T R) v
# If v is an eigenvector of R^T R with eigenvalue λ, then |Rv|^2 = λ|v|^2
# E8 roots have |v|^2 = 2 (norm 2)
# So |Rv|^2 = λ × 2 for roots in the λ-eigenspace

# But roots are NOT eigenvectors in general — they're linear combinations.
# The shell norms we observed (4 and 4+4phi) must correspond to the eigenvalues somehow.

# Check: are the eigenvalues exactly {0, 4, 4+4phi}?
eigval_set = set()
for e in eigs:
    eigval_set.add(e)

print(f"  Distinct eigenvalues of R^T R: {len(eigval_set)}")
for e in sorted(eigval_set, key=lambda x: float(x.list()[0] + (x.list()[1] if len(x.list()) > 1 else 0) * phi_f)):
    coeffs = e.list()
    a = coeffs[0]
    b = coeffs[1] if len(coeffs) > 1 else 0
    print(f"    {a} + {b}·phi = {float(a + b * phi_f):.6f}")

# Now verify on actual E8 roots
print(f"\n  Verifying on actual E8 roots:")
from itertools import product as iprod

roots = []
for i in range(8):
    for j in range(i+1, 8):
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                v = [0]*8
                v[i] = s1
                v[j] = s2
                roots.append(vector(K, v))
for signs in iprod([1, -1], repeat=8):
    if sum(1 for s in signs if s == -1) % 2 == 0:
        roots.append(vector(K, [K(s)/2 for s in signs]))

print(f"  {len(roots)} E8 roots")

# Compute |Rv|^2 for each root
shell_norms = Counter()
for r in roots:
    v4 = R * r
    nsq = sum(c^2 for c in v4)
    shell_norms[nsq] += 1

print(f"\n  Projected norms |Rv|^2:")
for nsq, count in sorted(shell_norms.items(), key=lambda x: float(x[0].list()[0] + (x[0].list()[1] if len(x[0].list()) > 1 else 0) * phi_f)):
    coeffs = nsq.list()
    a = coeffs[0]
    b = coeffs[1] if len(coeffs) > 1 else 0
    numerical = float(a + b * phi_f)
    print(f"    {a} + {b}·phi = {numerical:.4f}: {count} roots")

# Check: are these exactly the non-zero eigenvalues of R^T R?
print(f"\n  Shell norms vs R^T R eigenvalues:")
for nsq in shell_norms.keys():
    if nsq in eigval_set:
        print(f"    {nsq} is an eigenvalue of R^T R  ✓")
    else:
        print(f"    {nsq} is NOT an eigenvalue of R^T R")
        # But it could be the eigenvalue × |v|^2
        # For norm-2 roots: |Rv|^2 = v^T (R^T R) v
        # If v has components in multiple eigenspaces, this is a weighted sum
        # For the shell norm to be EXACTLY one eigenvalue, the root must be
        # entirely in one eigenspace

# ═══════════════════════════════════════════════════════════════════════
# 5. R R^T (the 4×4 version)
# ═══════════════════════════════════════════════════════════════════════
print(f"\n§5 R R^T (the 4×4 Gram matrix):")

G4 = R * R.transpose()
print(f"  R R^T is {G4.nrows()}×{G4.ncols()}")

eigs4 = G4.eigenvalues()
print(f"  Eigenvalues:")
for e in sorted(set(eigs4), key=lambda x: float(x.list()[0] + (x.list()[1] if len(x.list()) > 1 else 0) * phi_f)):
    coeffs = e.list()
    a = coeffs[0]
    b = coeffs[1] if len(coeffs) > 1 else 0
    numerical = float(a + b * phi_f)
    mult = eigs4.count(e)
    print(f"    {a} + {b}·phi = {numerical:.4f} (mult {mult})")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" RESULT")
print("=" * 72)
