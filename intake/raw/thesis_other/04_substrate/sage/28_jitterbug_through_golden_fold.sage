# =============================================================================
# 28_jitterbug_through_golden_fold.sage
# The jitterbug's two modes through the Elser-Sloane golden fold
#
# GRAVITY = the jitterbug TRANSFORMATION (cuboctahedron → octahedron, t=1→0)
# EM      = the jitterbug OSCILLATION (cuboctahedron ↔ icosahedron, t=1↔φ)
#
# THE COMPUTATION:
#   1. Build jitterbug vertices v(t) = {(±1, ±t, 0) and cyclic} at t=1 and t=φ
#   2. Embed them in 8D (pad with zeros into the E8 ambient space)
#   3. Apply the rotation matrix R
#   4. Compute projected norms: do cuboctahedron → Shell 1 and icosahedron → Shell 2?
#   5. The octahedron (t=0): what happens at the gravity endpoint?
#   6. The physical reading: gravity vs EM as two modes of one fold
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

K.<phi_a> = NumberField(x^2 - x - 1)
phi_f = float((1 + sqrt(5))/2)

print("=" * 72)
print(" JITTERBUG THROUGH THE GOLDEN FOLD")
print(" Gravity = transformation | EM = oscillation")
print("=" * 72)

# The rotation matrix
R = matrix(K, [
    [1, phi_a, 0, -1, phi_a, 0, 0, 0],
    [phi_a, 0, 1, phi_a, 0, -1, 0, 0],
    [0, 1, phi_a, 0, -1, phi_a, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_a^2, 1/phi_a],
])

# ═══════════════════════════════════════════════════════════════════════
# 1. THE JITTERBUG VERTICES
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 THE JITTERBUG FAMILY v(t) = {(±1, ±t, 0) and cyclic}:")

def jitterbug_vertices(t):
    """Generate 12 jitterbug vertices at parameter t."""
    verts = []
    # (±1, ±t, 0) and cyclic permutations of (1, t, 0)
    for perm in [(0,1,2), (1,2,0), (2,0,1)]:
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                v = [K(0)]*3
                v[perm[0]] = K(s1)
                v[perm[1]] = K(s2) * t
                verts.append(vector(K, v))
    return verts

# t = 1: cuboctahedron (flat spacetime, Higgs saddle)
cuboct = jitterbug_vertices(K(1))
print(f"  t = 1 (cuboctahedron): {len(cuboct)} vertices")
for v in cuboct[:4]:
    print(f"    {v}")
print(f"    ...")

# t = φ: icosahedron (golden/shear/EM)
phi_K = phi_a + 1  # phi_a = 1/φ_golden, so φ_golden = phi_a + 1 = φ²...
# Wait: phi_a satisfies phi_a² + phi_a - 1 = 0, so phi_a = (-1+√5)/2 ≈ 0.618 = 1/φ_golden
# The golden ratio φ_golden = (1+√5)/2 = phi_a + 1 = phi_a² + phi_a + 1 - 1 = ...
# Actually: phi_a + 1 = (-1+√5)/2 + 1 = (1+√5)/2 = φ_golden. YES.
phi_golden = phi_a + 1  # = the golden ratio 1.618...

icosa = jitterbug_vertices(phi_golden)
print(f"\n  t = φ (icosahedron): {len(icosa)} vertices")
for v in icosa[:4]:
    print(f"    {v}")
print(f"    ...")

# t = 0: octahedron (compressed, gravity endpoint)
octa_raw = jitterbug_vertices(K(0))
# At t=0, pairs collapse: (±1, 0, 0) and cyclic → only 6 distinct vertices
octa = list(set(tuple(v) for v in octa_raw))
print(f"\n  t = 0 (octahedron): {len(octa_raw)} raw → {len(octa)} distinct vertices")

# ═══════════════════════════════════════════════════════════════════════
# 2. EMBED IN 8D AND PROJECT
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 EMBED IN 8D (pad with 5 zeros) AND PROJECT:")

def embed_and_project(verts_3d, label):
    """Embed 3D vertices in 8D and apply the rotation matrix."""
    print(f"\n  {label}:")
    norms = []
    for v3 in verts_3d:
        # Embed: (x, y, z) → (x, y, z, 0, 0, 0, 0, 0)
        v8 = vector(K, list(v3) + [K(0)]*5)
        v4 = R * v8
        nsq = sum(c^2 for c in v4)
        coeffs = nsq.list()
        a = coeffs[0]
        b = coeffs[1] if len(coeffs) > 1 else 0
        numerical = float(a + b * phi_f)
        norms.append((numerical, a, b))

    # Group by norm
    from collections import Counter
    norm_counts = Counter()
    for n, a, b in norms:
        norm_counts[round(n, 4)] += 1

    for n in sorted(norm_counts.keys()):
        count = norm_counts[n]
        # Find the exact value
        for nn, a, b in norms:
            if abs(nn - n) < 0.001:
                break
        shell = ""
        if abs(n - 4.0) < 0.01:
            shell = "= σ₁ = 4 → SHELL 1 (rational/crystallographic)"
        elif abs(n - 10.472) < 0.01:
            shell = "= σ₁φ² = 4φ² → SHELL 2 (golden/quasicrystalline)"
        elif abs(n - 0) < 0.01:
            shell = "= 0 (KERNEL — collapsed to origin)"
        else:
            shell = f"(a={a}, b={b})"

        print(f"    |Rv|² = {n:8.4f}: {count:3d} vertices  {shell}")

    return norms

cuboct_norms = embed_and_project(cuboct, "CUBOCTAHEDRON (t=1, flat spacetime)")
icosa_norms = embed_and_project(icosa, "ICOSAHEDRON (t=φ, golden/EM)")

# Octahedron — use the distinct vertices
octa_verts = [vector(K, list(v)) for v in octa]
octa_norms = embed_and_project(octa_verts, "OCTAHEDRON (t=0, compressed/gravity)")

# ═══════════════════════════════════════════════════════════════════════
# 3. ALSO TRY DIFFERENT EMBEDDINGS
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 ALTERNATIVE EMBEDDINGS (coords 4-6 instead of 0-2):")

def embed_456_and_project(verts_3d, label):
    """Embed 3D vertices at positions 3,4,5 in 8D."""
    print(f"\n  {label} (embedded at coords 3,4,5):")
    norms = []
    for v3 in verts_3d:
        v8 = vector(K, [K(0)]*3 + list(v3) + [K(0)]*2)
        v4 = R * v8
        nsq = sum(c^2 for c in v4)
        coeffs = nsq.list()
        a = coeffs[0]
        b = coeffs[1] if len(coeffs) > 1 else 0
        numerical = float(a + b * phi_f)
        norms.append(numerical)

    from collections import Counter
    norm_counts = Counter(round(n, 4) for n in norms)
    for n in sorted(norm_counts.keys()):
        shell = ""
        if abs(n - 4.0) < 0.01: shell = "→ SHELL 1"
        elif abs(n - 10.472) < 0.01: shell = "→ SHELL 2"
        elif abs(n - 0) < 0.01: shell = "→ KERNEL"
        print(f"    |Rv|² = {n:8.4f}: {norm_counts[n]:3d} vertices  {shell}")

embed_456_and_project(cuboct, "CUBOCTAHEDRON")
embed_456_and_project(icosa, "ICOSAHEDRON")

# ═══════════════════════════════════════════════════════════════════════
# 4. THE E8 ROOTS THAT ARE JITTERBUG VERTICES
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 WHICH E8 ROOTS ARE JITTERBUG VERTICES?")

# The cuboctahedron vertices (±1, ±1, 0) and cyclic are EXACTLY the
# D8 roots ±e_i ± e_j restricted to coordinates {0,1,2}.
# In the E8 root system, these are roots with support in the first 3 coords.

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

# Find E8 roots with support only in coords {0,1,2}
cuboct_e8 = []
for r in roots:
    if all(r[j] == 0 for j in range(3, 8)) and r != vector(K, [0]*8):
        cuboct_e8.append(r)

print(f"  E8 roots with support in coords {{0,1,2}}: {len(cuboct_e8)}")
if len(cuboct_e8) > 0:
    print(f"  These ARE the cuboctahedron vertices in the E8 root system!")

    # Project these actual E8 roots
    print(f"\n  Projecting these E8 roots through R:")
    for r in cuboct_e8[:6]:
        v4 = R * r
        nsq = sum(c^2 for c in v4)
        coeffs = nsq.list()
        a = coeffs[0]
        b = coeffs[1] if len(coeffs) > 1 else 0
        numerical = float(a + b * phi_f)
        shell = "Shell 1" if abs(numerical - 4) < 0.01 else "Shell 2" if abs(numerical - 10.472) < 0.01 else f"{numerical:.4f}"
        print(f"    {r} → |Rv|² = {numerical:.4f} = {shell}")

# ═══════════════════════════════════════════════════════════════════════
# 5. THE PHYSICAL PICTURE
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 THE PHYSICAL PICTURE:")
print(f"""
  The jitterbug has TWO modes — two uses of the same v(t) family:

  MODE 1: TRANSFORMATION (gravity / compression / Phase 1)
    cuboctahedron (t=1) → octahedron (t=0) → 2D → 1D → point
    This is the cascade descent: 24D → 16D → 8D → 3+1D
    Irreversible topology change (the Ricci flow surgery)
    The dimensional reduction IS gravity

  MODE 2: OSCILLATION (EM / shear / Phase 2)
    cuboctahedron (t=1) ↔ icosahedron (t=φ)
    This is the breathing on the frozen geometry
    Reversible geometric oscillation (the EM shear mode)
    The photon IS the Phase 2 breathing

  Under the golden fold:
    Cuboctahedron (t=1) → Shell 1 or Shell 2?
    Icosahedron (t=φ) → Shell 1 or Shell 2?
    Octahedron (t=0) → ?

  The RESULT tells us how the two physical modes map onto the
  two-shell Wick rotation structure.
""")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("=" * 72)
print(" RESULT")
print("=" * 72)
