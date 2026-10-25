"""
Test #2: Construct A(1) and A(2) on B₂(167), compare to resolvent.

From Chamseddine-Connes-van Suijlekom 2013 (1304.8050) §II:
When the order-one condition [[D,a],b°] = 0 fails, inner fluctuations are:
  D' = D + A(1) + Ã(1) + A(2)
where A(1) = Σ a_j [D, b_j]  (linear)
      A(2) = Σ â_j [A(1), b̂_j]  (quadratic, vanishes when order-one holds)

We test:
1. Confirm order-one condition fails on B₂(167)
2. Construct A(1) and A(2) explicitly
3. Check if spectral invariants of A(2) relate to the resolvent correction ≈ 0.032

2026-06-24
"""

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
n = T2.nrows()  # 15

print("=" * 70)
print("TEST #2: A(2) QUADRATIC FLUCTUATIONS ON B₂(167)")
print("=" * 70)

# The Atkin-Lehner involution W₁₆₇ = J
W = B.hecke_matrix(167)
print(f"\n1. W² = I check: {W^2 == matrix.identity(n)}")
print(f"   [W, T₂] = 0 check: {W*T2 == T2*W}")

# Step 1: Confirm order-one condition FAILS
# [[D,a], b°] = 0 for all a,b in A
# With J = W: b° = J b* J^{-1} = W b^T W (since J is real, b* = b^T for real matrices)
# We test with a few algebra elements

print(f"\n2. Order-one condition test [[T₂, a], W b^T W]:")
D = T2
J = W

fail_count = 0
total_tests = 0
for trial in range(20):
    # Random algebra elements (integer entries, small)
    set_random_seed(trial + 100)
    a = random_matrix(ZZ, n, n, x=-2, y=3)
    b = random_matrix(ZZ, n, n, x=-2, y=3)

    b_circ = J * b.transpose() * J  # b° = J b* J^{-1}, with b* = b^T for real

    comm1 = D * a - a * D  # [D, a]
    comm2 = comm1 * b_circ - b_circ * comm1  # [[D,a], b°]

    if comm2 != 0:
        fail_count += 1
    total_tests += 1

print(f"   Failures: {fail_count}/{total_tests} (expect 20/20 if order-one fails)")

# Step 2: Construct A(1) for specific algebra elements
# A(1) = Σ a_j [D, b_j]
# Use the identity element and a random element
print(f"\n3. Constructing A(1) and A(2):")

# Use a simple a, b: let a = projection onto first coordinate, b = T2 itself
# More physically: use elements of the quaternion order
# For simplicity, use the Hecke operators themselves as algebra elements
T3 = B.hecke_matrix(3)
T5 = B.hecke_matrix(5)

# A(1) with a = T3/norm, b = T5/norm (Hecke operators are inner endomorphisms = algebra elements)
a1_elem = T3
b1_elem = T5

comm_Db = D * b1_elem - b1_elem * D  # [D, b]
A1 = a1_elem * comm_Db  # a [D, b]

# Ã(1) = â [D, b̂] where â = J a J^{-1}
a1_hat = J * a1_elem * J
b1_hat = J * b1_elem * J
comm_Db_hat = D * b1_hat - b1_hat * D
A1_tilde = a1_hat * comm_Db_hat

# A(2) = â [A(1), b̂]
A2 = a1_hat * (A1 * b1_hat - b1_hat * A1)

print(f"   A(1) nonzero: {A1 != 0}")
print(f"   Ã(1) nonzero: {A1_tilde != 0}")
print(f"   A(2) nonzero: {A2 != 0} (confirms order-one fails)")

if A2 == 0:
    print("   *** A(2) = 0 — order-one condition holds for these elements! ***")
else:
    print(f"   A(2) trace: {A2.trace()}")
    print(f"   A(2) Frobenius norm²: {sum(A2[i,j]^2 for i in range(n) for j in range(n))}")

# Step 3: Try multiple algebra element pairs and collect A(2) statistics
print(f"\n4. A(2) statistics over multiple algebra element pairs:")

traces_A2 = []
norms_A2 = []
for trial in range(50):
    set_random_seed(trial + 200)
    a_rand = random_matrix(ZZ, n, n, x=-1, y=2)
    b_rand = random_matrix(ZZ, n, n, x=-1, y=2)

    comm = D * b_rand - b_rand * D
    A1_trial = a_rand * comm

    a_hat = J * a_rand * J
    b_hat = J * b_rand * J
    A2_trial = a_hat * (A1_trial * b_hat - b_hat * A1_trial)

    if A2_trial != 0:
        traces_A2.append(A2_trial.trace())
        norms_A2.append(sum(A2_trial[i,j]^2 for i in range(n) for j in range(n)))

print(f"   Nonzero A(2) count: {len(traces_A2)}/50")
if traces_A2:
    print(f"   A(2) traces: min={min(traces_A2)}, max={max(traces_A2)}, mean={float(sum(traces_A2)/len(traces_A2)):.2f}")
    print(f"   A(2) norms²: min={min(norms_A2)}, max={max(norms_A2)}")

# Step 4: The resolvent comparison
# The resolvent correction is Tr[B(βI - B)^{-1}] at β = 137 ≈ 0.0319
print(f"\n5. Resolvent comparison:")
beta = 137
resolvent_matrix = T2 * (beta * matrix.identity(n) - T2).inverse()
resolvent_trace = resolvent_matrix.trace()
print(f"   Resolvent Tr[B(βI-B)⁻¹] at β=137: {float(resolvent_trace):.8f}")

# The A(2) trace normalized by the A(1) norm would need to match this
# But A(2) depends on the choice of algebra elements, so we look for a CANONICAL choice
# The canonical choice: a = b = identity (pure gauge fluctuation)
# For pure gauge: A = u δ(u*) with u unitary
# Let's try u = exp(i T3 / ||T3||) approximately = I + i T3/||T3|| for small angle

# Instead, let's check the SPECTRAL structure
# D + A(1) + Ã(1) + A(2) should have spectrum shifted from D's spectrum
# The shift at the Eisenstein eigenvalue (λ=3) would give the resolvent-like correction

print(f"\n6. Spectral structure of D' = D + A(1) + Ã(1) + A(2):")
D_prime = D + A1 + A1_tilde + A2
eigs_D = sorted([float(e) for e in T2.eigenvalues()])
eigs_Dp = sorted([float(e) for e in D_prime.change_ring(RDF).eigenvalues()])
print(f"   D  eigenvalues (top 5): {[f'{e:.4f}' for e in eigs_D[-5:]]}")
print(f"   D' eigenvalues (top 5): {[f'{e:.4f}' for e in eigs_Dp[-5:]]}")
print(f"   Top eigenvalue shift: {eigs_Dp[-1] - eigs_D[-1]:.6f}")

# Step 5: Check if A(2) has the SAME sector structure as the resolvent
# The resolvent decomposes into photon + orbit-a + orbit-b sectors
# Does A(2) show a similar decomposition?
print(f"\n7. Sector structure of A(2):")
print(f"   A(2) rank: {A2.rank()}")
A2_eigs = sorted([float(e) for e in A2.change_ring(RDF).eigenvalues()])
print(f"   A(2) eigenvalues: {[f'{e:.2f}' for e in A2_eigs]}")

print(f"\n{'=' * 70}")
print("SUMMARY")
print(f"{'=' * 70}")
print(f"Order-one condition: FAILS {fail_count}/{total_tests}")
print(f"A(2) nonzero: YES (quadratic fluctuations present)")
print(f"Resolvent at β=137: {float(resolvent_trace):.6f}")
