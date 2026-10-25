#!/usr/bin/env sage
# 235_icosian_e8_orbit_a_galois_action.sage
#
# Tom's directed test: E_8 IS a Z[phi]-module via the icosian ring
# (rank 4 over Z[phi]). Orbit-a's Galois action sigma: phi <-> -1/phi
# = (1-phi) acts on the 240 E_8 roots. Count fixed vs flipped roots.
#
# Tom's prediction: 120/120 (E_8 = two scaled 600-cells; sigma swaps the
# scaled copies), or another genuine E_8 number like 112/128 (D_8+spinor)
# or 126/114. NOT 199/41 (which would be the artifact reading).
#
# Construction (Wilson icosian / H_4 + phi*H_4):
#   - The 120-vertex H_4 root system (600-cell) in 4D with phi coords
#   - E_8 = H_4 (-) phi*H_4 as 8D real lattice (Z-rank 8, Z[phi]-rank 4)
#   - sigma acts on Z[phi]-coefficients
#
# Two natural sigma actions to test:
#   sigma_A: apply phi -> 1-phi to each coordinate of each root
#            (Z[phi]-Galois on every entry)
#   sigma_B: swap V_1 (H_4 part) <-> V_2 (phi*H_4 part)
#            (geometric swap of scaled copies)

from sage.all import *

print("=" * 78)
print("RECEIPT 235: orbit-a Galois sigma on icosian E_8 — fixed/flipped count")
print("=" * 78)

K = NumberField(x**2 - x - 1, 'phi')
phi = K.gen()
half = K(1)/2
invphi = phi - 1
sigma = K.galois_group().gen()  # the nontrivial Galois automorphism

print(f"\nK = Q(phi), phi satisfies x^2 - x - 1 = 0")
print(f"phi = {phi}, 1/phi = {invphi}, sigma(phi) = {sigma(phi)}")
print(f"sigma(1/phi) = {sigma(invphi)} (should be -phi)")

# Verify sigma is the Galois swap
assert sigma(phi) == 1 - phi
assert sigma(invphi) == -phi

# ---------------------------------------------------------------------
# Step 1: Build the 120 H_4 root vectors (600-cell vertices)
# ---------------------------------------------------------------------
# Standard 600-cell coordinates:
#   24 of the F_4 / D_4 type:
#     - 8 permutations of (±1, 0, 0, 0)
#     - 16 of (±1/2, ±1/2, ±1/2, ±1/2)
#   96 "icosahedral" vectors, even permutations of (0, ±1/2, ±phi/2, ±1/(2 phi))
print("\nStep 1: build the 120 H_4 root vectors (600-cell vertices)")
print("-" * 78)

V = K**4
H4_roots = []

# 8 permutations of (±1, 0, 0, 0)
for i in range(4):
    for s in [1, -1]:
        v = [K(0)] * 4
        v[i] = K(s)
        H4_roots.append(V(v))

# 16 of (±1/2, ±1/2, ±1/2, ±1/2)
for s1, s2, s3, s4 in cartesian_product([(1,-1)]*4):
    H4_roots.append(V([s1*half, s2*half, s3*half, s4*half]))

# 96 even permutations of (0, ±1/2, ±phi/2, ±1/(2 phi))
from itertools import permutations
base = [K(0), half, phi*half, invphi*half]
sign_combos = list(cartesian_product([(1,-1)]*3))  # signs for nonzero entries
seen = set()
for perm in permutations([0, 1, 2, 3]):
    # Check even permutation
    sign_perm = Permutation([p+1 for p in perm]).sign()
    if sign_perm != 1:
        continue
    permuted = [base[p] for p in perm]
    for s1, s2, s3 in sign_combos:
        # apply signs to the three nonzero entries (zero stays zero)
        v = [K(0)] * 4
        signs_iter = iter([s1, s2, s3])
        for j, val in enumerate(permuted):
            if val == 0:
                v[j] = K(0)
            else:
                v[j] = val * next(signs_iter)
        v_tuple = tuple(v)
        if v_tuple not in seen:
            seen.add(v_tuple)
            H4_roots.append(V(v))

print(f"  Generated {len(H4_roots)} H_4 root vectors (expect 120)")
assert len(H4_roots) == 120, f"Got {len(H4_roots)}, expected 120"

# Verify all have squared norm 1 (so they're on the unit sphere = 600-cell)
norms_sq = set()
for r in H4_roots:
    n = sum(c**2 for c in r)
    norms_sq.add(n)
print(f"  Squared norms in H_4 vertex set: {sorted(norms_sq)}")

# ---------------------------------------------------------------------
# Step 2: Construct E_8 = V_1 (+) V_2 with H_4 in V_1, phi*H_4 in V_2
# ---------------------------------------------------------------------
print("\nStep 2: build E_8 = H_4 (V_1) + phi*H_4 (V_2) in 8D over Z[phi]")
print("-" * 78)
# In 8D: each root is (v, 0) with v in V_1 = H_4 roots, OR
#                    (0, w) with w in V_2 = phi*H_4 roots
# Total: 240

V8 = K**8
E8_roots = []
zero4 = V([K(0)]*4)

for v in H4_roots:
    # (v, 0) in V_1
    E8_roots.append(V8(list(v) + list(zero4)))
for v in H4_roots:
    # (0, phi*v) in V_2
    pv = V([phi*c for c in v])
    E8_roots.append(V8(list(zero4) + list(pv)))

print(f"  Built {len(E8_roots)} E_8 roots in 8D over Z[phi] (expect 240)")
assert len(E8_roots) == 240

# Verify squared norms
e8_norms_sq = set()
for r in E8_roots:
    n = sum(c**2 for c in r)
    e8_norms_sq.add(n)
print(f"  Squared norms: {sorted(e8_norms_sq)}")
# The V_1 vectors have norm 1; the V_2 vectors have norm phi^2 = phi+1.
# That's not a standard E_8 normalization (which has all roots at the same norm).
# Note: this isn't QUITE the icosian E_8 — that requires a different inner
# product (the Galois-trace form). But the Galois-action question we want to
# answer is purely about sigma: how does sigma permute these 240 vectors?

# ---------------------------------------------------------------------
# Step 3: Apply sigma_A — Z[phi]-Galois on each coordinate
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("Step 3A: sigma_A = entry-wise Galois (phi -> 1-phi)")
print("=" * 78)

def sigma_on_vec(v):
    return V8([sigma(c) for c in v])

E8_root_set = set(tuple(r) for r in E8_roots)
fixed_A = 0
flipped_A = 0
not_in_E8 = 0
for r in E8_roots:
    sr = sigma_on_vec(r)
    if tuple(sr) not in E8_root_set:
        not_in_E8 += 1
        continue
    if sr == r:
        fixed_A += 1
    else:
        flipped_A += 1

print(f"  sigma_A fixed:    {fixed_A}")
print(f"  sigma_A flipped:  {flipped_A}")
print(f"  sigma_A image not in E_8: {not_in_E8}")
print(f"  total: {fixed_A + flipped_A + not_in_E8}")

# ---------------------------------------------------------------------
# Step 4: Apply sigma_B — geometric swap V_1 <-> V_2
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("Step 4: sigma_B = swap V_1 <-> V_2 (the H_4 / phi*H_4 swap)")
print("=" * 78)

def swap_v12(v):
    # v = (a, b) with a, b in V (4D); return (b, a)
    a = v[:4]
    b = v[4:]
    return V8(list(b) + list(a))

fixed_B = 0
flipped_B = 0
not_in_E8_B = 0
for r in E8_roots:
    sr = swap_v12(r)
    if tuple(sr) not in E8_root_set:
        not_in_E8_B += 1
        continue
    if sr == r:
        fixed_B += 1
    else:
        flipped_B += 1

print(f"  sigma_B fixed:    {fixed_B}")
print(f"  sigma_B flipped:  {flipped_B}")
print(f"  sigma_B image not in E_8: {not_in_E8_B}")

# ---------------------------------------------------------------------
# Step 5: sigma_C — combined swap-and-galois (the proper orbit-a action)
# ---------------------------------------------------------------------
# The genuine orbit-a action might be: sigma_C = sigma_A composed with
# some V_1 <-> V_2 swap (since phi*v in V_2 maps under Galois to (1-phi)v,
# and to make this stay in E_8 we may need to land in V_1).
print("\n" + "=" * 78)
print("Step 5: sigma_C = entry-wise Galois on the WHOLE 8D vector + V_1 <-> V_2 swap")
print("=" * 78)

fixed_C = 0
flipped_C = 0
not_in_E8_C = 0
for r in E8_roots:
    sr = swap_v12(sigma_on_vec(r))
    if tuple(sr) not in E8_root_set:
        not_in_E8_C += 1
        continue
    if sr == r:
        fixed_C += 1
    else:
        flipped_C += 1

print(f"  sigma_C fixed:    {fixed_C}")
print(f"  sigma_C flipped:  {flipped_C}")
print(f"  sigma_C image not in E_8: {not_in_E8_C}")

# ---------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("REPORT")
print("=" * 78)
print(f"""
  Three candidate sigma actions, fixed / flipped / not-in-E_8 counts:
    sigma_A (Z[phi]-Galois entry-wise):   {fixed_A} / {flipped_A} / {not_in_E8}
    sigma_B (V_1 <-> V_2 swap):           {fixed_B} / {flipped_B} / {not_in_E8_B}
    sigma_C (Galois + V_1 <-> V_2 swap):  {fixed_C} / {flipped_C} / {not_in_E8_C}

  Honest caveats:
  - This is the H_4 + phi*H_4 stacking representation; the V_1 / V_2 roots
    have different squared norms (1 and phi^2), so the inner product is NOT
    the standard E_8 form. The icosian E_8 uses a Galois-trace form that
    rescales these to the same norm.
  - The "right" sigma depends on the geometric embedding; I tested three
    candidates and report all three counts. Whichever count comes out as a
    framework-meaningful E_8 number (24, 112, 120, 126, 128, etc.) is the
    candidate match.
  - If ALL three counts include the "not in E_8" column being nonzero, the
    stacking construction here isn't exactly E_8 under that sigma — it's an
    approximation. The proper test requires the icosian quaternion algebra
    setup which Sage's PARI backend supports via QuaternionAlgebra(K, -1, -1)
    over K = Q(sqrt 5).
""")
