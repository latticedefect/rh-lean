# =============================================================================
# 21_kerr_orbits_under_golden_fold.sage
# The BPT orbit radii under the Elser-Sloane golden fold
#
# What happens when you project the E₈ roots through the rotation matrix
# and then look at where the Kerr orbit structure lands?
#
# 1. Apply the rotation matrix to all 240 roots → 4D projected vectors
# 2. Classify by projected norm (the shell structure in detail)
# 3. The inner-product structure WITHIN each shell
# 4. The prograde/retrograde split under the golden fold
# 5. The orbit-a eigenvalue content per shell
# 6. The 3D projection → where do the BPT radii {1,2,4,9} land?
# 7. The golden spiral's intersection with the Miller planes
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from collections import Counter
from itertools import product as iprod

phi = (1 + sqrt(5)) / 2
phi_f = float(phi)

print("=" * 72)
print(" KERR ORBITS UNDER THE GOLDEN FOLD")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. BUILD E₈ ROOTS AND THE ROTATION MATRIX
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 SETUP:")

# E₈ roots (explicit construction)
roots = []
for i in range(8):
    for j in range(i+1, 8):
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                v = [0]*8
                v[i] = s1
                v[j] = s2
                roots.append(vector(QQ, v))
for signs in iprod([1, -1], repeat=8):
    if sum(1 for s in signs if s == -1) % 2 == 0:
        roots.append(vector(QQ, [s/2 for s in signs]))
assert len(roots) == 240

# The rotation matrix (from theoryofeverything.org)
# Working in the algebraic number field Q(φ)
K.<phi_alg> = NumberField(x^2 - x - 1)
# phi_alg is the golden ratio (positive root of x² - x - 1)

R_entries = [
    [1,       phi_alg,   0,  -1,  phi_alg,    0,         0,             0],
    [phi_alg,   0,       1,  phi_alg,  0,     -1,         0,             0],
    [0,         1, phi_alg,    0,     -1,  phi_alg,       0,             0],
    [0,         0,       0,    0,      0,       0, phi_alg^2, 1/phi_alg],
]

R = matrix(K, R_entries)
print(f"  240 E₈ roots, rotation matrix R (4×8 over Q(φ))")

# ═══════════════════════════════════════════════════════════════════════
# 2. PROJECT ALL ROOTS → 4D
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 PROJECTION TO 4D:")

projected = []
norms_sq = []
for r in roots:
    r_K = vector(K, r)  # embed in Q(φ)
    v4 = R * r_K
    nsq = sum(c^2 for c in v4)
    projected.append(v4)
    norms_sq.append(nsq)

# Classify by norm²
# In Q(φ): a + b*phi_alg. We want the numerical values.
norm_values = []
for ns in norms_sq:
    # Extract a + b*phi from the number field element
    coeffs = ns.list()  # [a, b] where ns = a + b*phi_alg
    a_val = float(coeffs[0])
    b_val = float(coeffs[1]) if len(coeffs) > 1 else 0
    numerical = a_val + b_val * phi_f
    norm_values.append(numerical)

# Bin by rounded norm²
bins = Counter()
for nv in norm_values:
    bins[round(nv, 4)] += 1

print(f"  Shells by |π_∥|²:")
for ns in sorted(bins.keys()):
    count = bins[ns]
    # Try to identify as framework quantity
    ratio_to_phi = ns / phi_f if phi_f != 0 else 0
    ratio_to_phi2 = ns / phi_f**2 if phi_f != 0 else 0
    ids = []
    if abs(ns - 4) < 0.01: ids.append("σ₁ = BPT photon sphere (d=8)")
    if abs(ns - 2*(1+phi_f)) < 0.01: ids.append(f"2(1+φ) = 2φ² = {2*phi_f**2:.3f}")
    if abs(ns - 2*(2+phi_f)) < 0.01: ids.append(f"2(2+φ) = {2*(2+phi_f):.3f}")
    if abs(ns - (3+phi_f)) < 0.01: ids.append(f"3+φ = {3+phi_f:.3f}")
    if abs(ns - 2*phi_f**2) < 0.01: ids.append(f"2φ² = {2*phi_f**2:.3f}")
    if abs(ns - 5) < 0.01: ids.append("S = coplanar")
    if abs(ns - 8) < 0.01: ids.append("rank(E₈)")
    if abs(ns - phi_f**2 * 4) < 0.01: ids.append(f"4φ² = σ₁·φ²")

    id_str = " = ".join(ids) if ids else ""
    print(f"    |π_∥|² = {ns:10.4f}: {count:4d} roots  {id_str}")

# ═══════════════════════════════════════════════════════════════════════
# 3. THE NORM² VALUES IN EXACT FORM (Q(φ))
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 EXACT NORM² VALUES IN Q(φ):")

exact_norms = set()
for ns in norms_sq:
    exact_norms.add(ns)

for ns in sorted(exact_norms, key=lambda x: float(x.list()[0] + (x.list()[1] if len(x.list()) > 1 else 0) * phi_f)):
    coeffs = ns.list()
    a = coeffs[0]
    b = coeffs[1] if len(coeffs) > 1 else 0
    numerical = float(a + b * phi_f)
    count = sum(1 for n in norms_sq if n == ns)

    # Framework readings of a + b·φ
    ids = []
    if a == 2 and b == 2: ids.append("2 + 2φ = 2φ² = 2(φ+1)")
    if a == 4 and b == 6: ids.append("4 + 6φ = 2(2+3φ) = 2(S-1+n_c·φ)")
    if a == 4 and b == 0: ids.append("4 = σ₁")
    if a == 0 and b == 0: ids.append("0")

    id_str = f"  ({', '.join(ids)})" if ids else ""
    print(f"    {a} + {b}·φ = {numerical:10.4f}: {count:4d} roots{id_str}")

# ═══════════════════════════════════════════════════════════════════════
# 4. PROGRADE / RETROGRADE UNDER THE FOLD
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 PROGRADE / RETROGRADE SPLIT:")

# The [111] direction in 8D projects to... what in 4D?
e111_8d = vector(K, [1,1,1,0,0,0,0,0])  # [111] in the spatial part
v111_4d = R * e111_8d
v111_components = [c.list() for c in v111_4d]
print(f"  [111] in 8D → projected 4D: ({', '.join(str(c) for c in v111_4d)})")
v111_norm_exact = sum(c^2 for c in v111_4d)
v111_coeffs = v111_norm_exact.list()
v111_norm = float(v111_coeffs[0] + (v111_coeffs[1] if len(v111_coeffs) > 1 else 0) * phi_f)
print(f"  |π([111])|² = {v111_norm:.4f}")

# The three Miller directions
miller = [
    vector(K, [1,1,0,0,0,0,0,0]),  # [110]
    vector(K, [1,0,1,0,0,0,0,0]),  # [101]
    vector(K, [0,1,1,0,0,0,0,0]),  # [011]
]
print(f"\n  Miller plane projections:")
for i, m in enumerate(miller):
    vm = R * m
    nm_exact = sum(c^2 for c in vm)
    nm_c = nm_exact.list()
    nm = float(nm_c[0] + (nm_c[1] if len(nm_c) > 1 else 0) * phi_f)
    # Dot with [111]_4d
    dot_exact = sum(vm[k] * v111_4d[k] for k in range(4))
    dot_c = dot_exact.list()
    dot_111 = float(dot_c[0] + (dot_c[1] if len(dot_c) > 1 else 0) * phi_f)
    cos_sq = float(dot_111)**2 / (nm * v111_norm) if nm > 0 and v111_norm > 0 else 0
    print(f"    [{['110','101','011'][i]}] → |π|² = {nm:.4f}, cos²([111]) = {cos_sq:.4f}")

# ═══════════════════════════════════════════════════════════════════════
# 5. THE BPT RADII IN THE PROJECTED SPACE
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 BPT ORBIT RADII {1, 2, 4, 9} IN THE PROJECTION:")

# The BPT radii are r/M = {1, 2, 4, 9}
# In the E₈ root system, these correspond to root-pair separations
# at specific inner products. Let's look at what the projected norms
# tell us about the orbit structure.

# The Kerr cell has radii {1, 2, 4, 9} in units of M.
# In root-lattice units (norm 2), the relevant distances are:
# |α - β|² = 2(2 - ⟨α,β⟩): ip=1 → dist²=2, ip=0 → dist²=4, ip=-1 → dist²=6, ip=-2 → dist²=8

print("  Root-pair distances → orbit radii:")
print("    ⟨α,β⟩ = +1: |α-β|² = 2  → r/M = 1 (horizon)")
print("    ⟨α,β⟩ =  0: |α-β|² = 4  → r/M = 2 (ergosphere)")
print("    ⟨α,β⟩ = -1: |α-β|² = 6  → r/M = 3 (not BPT)")
print("    ⟨α,β⟩ = -2: |α-β|² = 8  → r/M = 4 = σ₁ (photon sphere)")

# Now: what do these distances look like AFTER projection?
# For each inner product value, compute the PROJECTED distance
print("\n  Projected distances at each inner product:")

root0 = roots[0]
r0_K = vector(K, root0)
v0_4d = R * r0_K

for target_ip in [1, 0, -1, -2]:
    # Find a root with this inner product to root 0
    for i in range(1, 240):
        if roots[0].dot_product(roots[i]) == target_ip:
            ri_K = vector(K, roots[i])
            vi_4d = R * ri_K
            diff = v0_4d - vi_4d
            dsq_exact = sum(c^2 for c in diff)
            dsq_c = dsq_exact.list()
            dist_sq_4d = float(dsq_c[0] + (dsq_c[1] if len(dsq_c) > 1 else 0) * phi_f)
            dist_sq_8d = float(sum((roots[0][k] - roots[i][k])^2 for k in range(8)))

            print(f"    ⟨α₀,αᵢ⟩ = {target_ip:>2d}: |Δ|²_8D = {dist_sq_8d:.1f}, |Δ|²_4D = {dist_sq_4d:.4f}, ratio = {dist_sq_4d/dist_sq_8d:.4f}")
            break

# ═══════════════════════════════════════════════════════════════════════
# 6. THE ORBIT-a CONTENT PER SHELL
# ═══════════════════════════════════════════════════════════════════════
print("\n§6 ORBIT-a EIGENVALUE CONTENT PER SHELL:")

# The orbit-a eigenvalues of B₂(167) are {1/φ, -φ}
# These are the entries of the rotation matrix
# In the projected space, the orbit-a content appears as the
# φ-component of the projected vector

# For each root, decompose its projected 4D vector into
# "rational part" and "φ part"
phi_content = []
for v4 in projected:
    # Each component is a + b·φ in Q(φ)
    total_phi = 0
    total_rat = 0
    for c in v4:
        coeffs = c.list()
        total_rat += abs(float(coeffs[0]))
        total_phi += abs(float(coeffs[1])) if len(coeffs) > 1 else 0
    phi_content.append((total_rat, total_phi))

# Group by shell
print("  Per-shell golden content (|φ-coefficient| summed over components):")
shell_phi = {}
for i in range(240):
    ns = round(norm_values[i], 4)
    if ns not in shell_phi:
        shell_phi[ns] = []
    shell_phi[ns].append(phi_content[i])

for ns in sorted(shell_phi.keys()):
    rats = [p[0] for p in shell_phi[ns]]
    phis = [p[1] for p in shell_phi[ns]]
    mean_rat = sum(rats) / len(rats)
    mean_phi = sum(phis) / len(phis)
    ratio = mean_phi / mean_rat if mean_rat > 0 else float('inf')
    print(f"    |π|² = {ns:10.4f}: {len(shell_phi[ns]):4d} roots, "
          f"mean |rational| = {mean_rat:.3f}, mean |φ| = {mean_phi:.3f}, "
          f"φ/rat = {ratio:.3f}")

# ═══════════════════════════════════════════════════════════════════════
# 7. THE ANTIPODAL STRUCTURE UNDER PROJECTION
# ═══════════════════════════════════════════════════════════════════════
print("\n§7 ANTIPODAL STRUCTURE (α, -α) UNDER PROJECTION:")

# For each root α, -α projects to -π(α). So antipodal pairs
# project to antipodal points in 4D. But are they in the same shell?
# Obviously yes: |π(-α)|² = |π(α)|².

# More interesting: the 120 positive roots → one hemisphere of each shell
# and the 120 negative roots → the other hemisphere.

# The prograde/retrograde split in Kerr = the α/-α split in E₈
# = the two H₄ 600-cells.

# Verify the two shells ARE the two halves
shell1_indices = [i for i in range(240) if round(norm_values[i], 4) == sorted(bins.keys())[0]]
shell2_indices = [i for i in range(240) if round(norm_values[i], 4) == sorted(bins.keys())[1]]

print(f"  Shell 1 ({sorted(bins.keys())[0]:.4f}): {len(shell1_indices)} roots")
print(f"  Shell 2 ({sorted(bins.keys())[1]:.4f}): {len(shell2_indices)} roots")

# Check: are the 120 antipodal pairs split between shells?
cross_shell_antipodal = 0
same_shell_antipodal = 0
for i in range(240):
    neg_i = None
    for j in range(240):
        if all(roots[i][k] + roots[j][k] == 0 for k in range(8)):
            neg_i = j
            break
    if neg_i is not None:
        if round(norm_values[i], 4) == round(norm_values[neg_i], 4):
            same_shell_antipodal += 1
        else:
            cross_shell_antipodal += 1

print(f"  Antipodal pairs in SAME shell: {same_shell_antipodal // 2}")
print(f"  Antipodal pairs ACROSS shells: {cross_shell_antipodal // 2}")

# ═══════════════════════════════════════════════════════════════════════
# 8. THE INNER-PRODUCT STRUCTURE WITHIN EACH SHELL
# ═══════════════════════════════════════════════════════════════════════
print("\n§8 INNER-PRODUCT STRUCTURE WITHIN SHELLS:")

for ns_val in sorted(bins.keys()):
    indices = [i for i in range(240) if round(norm_values[i], 4) == ns_val]
    if len(indices) < 2:
        continue

    ip_within = Counter()
    for ii in range(len(indices)):
        for jj in range(ii+1, len(indices)):
            ip = roots[indices[ii]].dot_product(roots[indices[jj]])
            ip_within[ip] += 1

    print(f"\n  Shell |π|² = {ns_val:.4f} ({len(indices)} roots):")
    for ip in sorted(ip_within.keys()):
        fw = ""
        if ip == 1: fw = "(neighbors = edges)"
        if ip == 0: fw = "(orthogonal)"
        if ip == -1: fw = "(obtuse)"
        if ip == -2: fw = "(antipodal)"
        print(f"    ⟨α,β⟩ = {int(ip):>3d}: {int(ip_within[ip]):>5d} pairs  {fw}")

    # Edges within shell
    edges_within = int(ip_within.get(1, 0))
    max_edges = len(indices) * (len(indices) - 1) // 2
    print(f"    Edges within shell: {edges_within}/{max_edges} "
          f"({float(100*edges_within/max_edges):.1f}%)")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" KEY RESULTS")
print("=" * 72)
