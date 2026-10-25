# =============================================================================
# 33_shell_structure_per_node.sage
# How do the 16 microstates per supersingular curve split between
# Shell 1 (rational, σ₁=4) and Shell 2 (golden, σ₁φ²)?
#
# Cross-reference the 15×16 independent-set partition (script 19)
# with the Elser-Sloane shell assignment (script 32).
#
# Also: do the shells show cubic/hexagonal/pentagonal/heptagonal
# structure? And how does the shell structure relate to the
# cascade dimensions d=8, d=16, d=24?
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from itertools import combinations

RF = RealField(100)
PHI = RF((1 + RF(5).sqrt()) / 2)

print("=" * 72)
print(" SHELL STRUCTURE PER SUPERSINGULAR CURVE NODE")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 BUILD THE E₈ ROOTS AND COMPUTE SHELL ASSIGNMENTS
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 BUILDING E₈ ROOTS AND SHELL ASSIGNMENTS")
print("-" * 60)

# The Elser-Sloane rotation matrix
R = matrix(RF, [
    [1, PHI, 0, -1, PHI, 0, 0, 0],
    [PHI, 0, 1, PHI, 0, -1, 0, 0],
    [0, 1, PHI, 0, -1, PHI, 0, 0],
    [0, 0, 0, 0, 0, 0, PHI**2, 1/PHI],
])

# Generate all 240 E₈ roots
roots = []
# Type 1: (±1, ±1, 0⁶) and permutations — 112 roots
for pos in combinations(range(8), 2):
    for s1 in [1, -1]:
        for s2 in [1, -1]:
            root = [0]*8
            root[pos[0]] = s1
            root[pos[1]] = s2
            roots.append(vector(ZZ, root))

# Type 2: (±½)⁸ with even minus count — 128 roots
for signs in range(256):
    root = []
    mc = 0
    for bit in range(8):
        if (signs >> bit) & 1:
            root.append(-1)
            mc += 1
        else:
            root.append(1)
    if mc % 2 == 0:
        roots.append(vector(ZZ, root))  # store as 2× to keep integer

# Fix: type 2 roots should be ±1/2, stored as integers ×2
# Actually let me rebuild properly with rationals
roots = []
for pos in combinations(range(8), 2):
    for s1 in [1, -1]:
        for s2 in [1, -1]:
            root = vector(QQ, [0]*8)
            root[pos[0]] = s1
            root[pos[1]] = s2
            roots.append(root)

for signs in range(256):
    root = []
    mc = 0
    for bit in range(8):
        if (signs >> bit) & 1:
            root.append(QQ(-1)/2)
            mc += 1
        else:
            root.append(QQ(1)/2)
    if mc % 2 == 0:
        roots.append(vector(QQ, root))

print("  Generated %d E₈ roots" % len(roots))

# Shell assignment: project and compute norm²
shell = []  # 1 or 2 for each root
norms_sq = []
for alpha in roots:
    proj = R * vector(RF, alpha)
    nsq = float(sum(x**2 for x in proj))
    norms_sq.append(nsq)
    if abs(nsq - 4.0) < 0.5:
        shell.append(1)
    elif abs(nsq - 4*float(PHI**2)) < 0.5:
        shell.append(2)
    else:
        shell.append(0)  # shouldn't happen

shell1_count = sum(1 for s in shell if s == 1)
shell2_count = sum(1 for s in shell if s == 2)
print("  Shell 1 (σ₁=4, rational): %d roots" % shell1_count)
print("  Shell 2 (σ₁φ², golden):   %d roots" % shell2_count)

# ═══════════════════════════════════════════════════════════════════════
# §2 BUILD THE 15×16 INDEPENDENT-SET PARTITION
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 THE 15×16 PARTITION (greedy independent sets)")
print("-" * 60)

# Adjacency: inner product = +1
def inner(a, b):
    return sum(float(a[i]*b[i]) for i in range(8))

# Greedy 15-coloring (same algorithm as script 19)
color = [-1] * 240
num_colors = 0

for i in range(240):
    if color[i] >= 0:
        continue
    # Start a new color class
    current_class = [i]
    color[i] = num_colors
    for j in range(i+1, 240):
        if color[j] >= 0:
            continue
        # Check if j is independent from all current class members
        ok = True
        for k in current_class:
            ip = inner(roots[k], roots[j])
            if abs(ip - 1.0) < 0.01:  # inner product +1 = adjacent
                ok = False
                break
        if ok:
            color[j] = num_colors
            current_class.append(j)
            if len(current_class) == 16:
                break
    num_colors += 1

print("  %d color classes (should be 15)" % num_colors)
class_sizes = [sum(1 for c in color if c == k) for k in range(num_colors)]
print("  Class sizes: %s" % class_sizes)

# ═══════════════════════════════════════════════════════════════════════
# §3 SHELL SPLIT PER NODE (PER COLOR CLASS)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 SHELL SPLIT PER SUPERSINGULAR CURVE TYPE")
print("-" * 60)

print("\n  %6s  %8s  %8s  %8s  %6s" % ("node", "Shell 1", "Shell 2", "total", "ratio"))
print("  " + "-" * 45)

node_shell1 = []
node_shell2 = []

for k in range(num_colors):
    s1 = sum(1 for i in range(240) if color[i] == k and shell[i] == 1)
    s2 = sum(1 for i in range(240) if color[i] == k and shell[i] == 2)
    node_shell1.append(s1)
    node_shell2.append(s2)
    ratio = s1/s2 if s2 > 0 else float('inf')
    print("  %6d  %8d  %8d  %8d  %6.2f" % (k, s1, s2, s1+s2, ratio))

total_s1 = sum(node_shell1)
total_s2 = sum(node_shell2)
print("  %6s  %8d  %8d  %8d" % ("TOTAL", total_s1, total_s2, total_s1+total_s2))

# ═══════════════════════════════════════════════════════════════════════
# §4 SHELL STRUCTURE: ROTATIONAL SYMMETRY TYPES
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 ROTATIONAL SYMMETRY IN THE SHELLS")
print("-" * 60)

# For each shell, compute the coordination structure
# How many neighbors does each root have within its shell vs across?
for sh in [1, 2]:
    sh_roots = [i for i in range(240) if shell[i] == sh]
    intra = 0
    cross = 0
    for i in sh_roots:
        for j in range(240):
            if i != j and abs(inner(roots[i], roots[j]) - 1.0) < 0.01:
                if shell[j] == sh:
                    intra += 1
                else:
                    cross += 1

    print("  Shell %d (%d roots):" % (sh, len(sh_roots)))
    print("    Intra-shell neighbor pairs: %d" % (intra // 2))
    print("    Cross-shell neighbor pairs: %d" % (cross // 2))
    print("    Intra/total = %.4f" % (intra / (intra + cross)) if (intra+cross) > 0 else "")

# ═══════════════════════════════════════════════════════════════════════
# §5 COORDINATION SHELLS: HOW MANY SHELLS AT EACH DISTANCE?
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 COORDINATION SHELLS BY INNER PRODUCT")
print("-" * 60)

# For a fixed root, count roots at each inner product value, split by shell
ref = roots[0]
ref_shell = shell[0]

ip_counts = {}
for j in range(1, 240):
    ip = round(inner(roots[0], roots[j]), 2)
    sh = shell[j]
    key = (ip, sh)
    ip_counts[key] = ip_counts.get(key, 0) + 1

print("  From root 0 (shell %d):" % ref_shell)
print("  %8s  %10s  %10s  %10s" % ("ip", "Shell 1", "Shell 2", "total"))
print("  " + "-" * 42)

for ip in sorted(set(k[0] for k in ip_counts.keys()), reverse=True):
    s1 = ip_counts.get((ip, 1), 0)
    s2 = ip_counts.get((ip, 2), 0)
    total = s1 + s2
    # Identify
    ident = ""
    if abs(ip - 1.0) < 0.01: ident = "neighbors (56 total)"
    if abs(ip - 0.0) < 0.01: ident = "orthogonal"
    if abs(ip + 1.0) < 0.01: ident = "obtuse"
    if abs(ip + 2.0) < 0.01: ident = "antipodal"
    if abs(ip - 2.0) < 0.01: ident = "same root"
    print("  %8.1f  %10d  %10d  %10d  %s" % (ip, s1, s2, total, ident))

# ═══════════════════════════════════════════════════════════════════════
# §6 THE CASCADE DIMENSION STRUCTURE
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 CASCADE DIMENSION STRUCTURE IN THE SHELLS")
print("-" * 60)

# At d=8: the first 8 coordinates of E₈ roots
# Shell assignment depends on coordinates 1-6 (Block 1 of R) and 7-8 (Block 2)
# Roots with zero coordinates 7-8 are "d=8 only"
# Roots with nonzero coordinates 7-8 access the phason space (higher dimensions)

d8_only = [i for i in range(240) if abs(float(roots[i][6])) < 0.01 and abs(float(roots[i][7])) < 0.01]
has_phason = [i for i in range(240) if abs(float(roots[i][6])) > 0.01 or abs(float(roots[i][7])) > 0.01]

d8_s1 = sum(1 for i in d8_only if shell[i] == 1)
d8_s2 = sum(1 for i in d8_only if shell[i] == 2)
ph_s1 = sum(1 for i in has_phason if shell[i] == 1)
ph_s2 = sum(1 for i in has_phason if shell[i] == 2)

print("  Roots with zero phason coordinates (7,8) — 'd=8 only':")
print("    count = %d, Shell 1: %d, Shell 2: %d" % (len(d8_only), d8_s1, d8_s2))

print("  Roots with nonzero phason coordinates — 'higher dimensional':")
print("    count = %d, Shell 1: %d, Shell 2: %d" % (len(has_phason), ph_s1, ph_s2))

# The phason roots access the 4th row of R which has entries {φ², 1/φ}
# These should be preferentially Shell 2 (golden)
print()
if len(has_phason) > 0:
    print("  Phason roots Shell 2 fraction: %.4f" % (ph_s2 / len(has_phason)))
    print("  d=8-only roots Shell 2 fraction: %.4f" % (d8_s2 / len(d8_only)))
    print("  Does the phason space favor Shell 2 (golden)? %s" %
          ("YES" if ph_s2/len(has_phason) > d8_s2/len(d8_only) else "NO"))

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
