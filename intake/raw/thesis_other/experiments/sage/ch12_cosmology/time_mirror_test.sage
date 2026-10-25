"""
Test: Is the factor of 2 a time mirror?

If W = Atkin-Lehner IS the time-reversal operator:
- [W, B₂] = 0 means dynamics is time-symmetric
- N₊ modes are time-symmetric, N₋ modes are time-antisymmetric
- The orbit-a (golden) eigenvectors should be exactly the W = -1 eigenvectors

Test at all four framework levels.

2026-06-25
"""

print("=" * 70)
print("TIME MIRROR TEST: W as time reversal on B₂(p)")
print("=" * 70)

levels = [167, 197, 263, 349]
names = ['vacuum', 'electron', 'muon', 'tau']

for p, name in zip(levels, names):
    print(f"\n{'─' * 60}")
    print(f"Level p = {p} ({name})")
    print(f"{'─' * 60}")

    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    W = B.hecke_matrix(p)
    n = T2.nrows()

    # Basic checks
    print(f"  W² = I: {W^2 == matrix.identity(n)}")
    print(f"  [W, T₂] = 0: {W*T2 == T2*W}")

    # W eigenspaces
    W_eigs = W.eigenvalues()
    N_plus = sum(1 for e in W_eigs if e == 1)
    N_minus = sum(1 for e in W_eigs if e == -1)
    print(f"  N₊ = {N_plus}, N₋ = {N_minus}")

    # Get W eigenspaces explicitly
    V_plus = (W - matrix.identity(n)).right_kernel()  # W = +1
    V_minus = (W + matrix.identity(n)).right_kernel()  # W = -1

    # Get T2 eigenvalues restricted to each W-eigenspace
    # Project T2 onto V_plus and V_minus
    if V_plus.dimension() > 0:
        basis_plus = V_plus.basis_matrix()
        T2_plus = basis_plus * T2 * basis_plus.transpose()
        eigs_plus = sorted([float(e) for e in T2_plus.change_ring(RDF).eigenvalues()])
    else:
        eigs_plus = []

    if V_minus.dimension() > 0:
        basis_minus = V_minus.basis_matrix()
        T2_minus = basis_minus * T2 * basis_minus.transpose()
        eigs_minus = sorted([float(e) for e in T2_minus.change_ring(RDF).eigenvalues()])
    else:
        eigs_minus = []

    print(f"  T₂ eigenvalues in W=+1 sector: {[f'{e:.4f}' for e in eigs_plus]}")
    print(f"  T₂ eigenvalues in W=-1 sector: {[f'{e:.4f}' for e in eigs_minus]}")

    # Check: is the Eisenstein (λ=3) in W=+1?
    has_3_plus = any(abs(e - 3.0) < 0.001 for e in eigs_plus)
    has_3_minus = any(abs(e - 3.0) < 0.001 for e in eigs_minus)
    print(f"  Photon (λ=3) in W=+1: {has_3_plus}")
    print(f"  Photon (λ=3) in W=-1: {has_3_minus}")

    # Check: orbit-a eigenvalues {1/φ, -φ} = {0.618, -1.618}
    phi_val = float((1+sqrt(RDF(5)))/2)
    has_golden_plus = any(abs(e - 1/phi_val) < 0.01 for e in eigs_plus) or any(abs(e + phi_val) < 0.01 for e in eigs_plus)
    has_golden_minus = any(abs(e - 1/phi_val) < 0.01 for e in eigs_minus) or any(abs(e + phi_val) < 0.01 for e in eigs_minus)
    if p == 167:
        print(f"  Golden (1/φ, -φ) in W=+1: {has_golden_plus}")
        print(f"  Golden (1/φ, -φ) in W=-1: {has_golden_minus}")

    # The time-mirror reading
    print(f"  → W=+1 (time-symmetric): {N_plus} modes")
    print(f"  → W=-1 (time-antisymmetric): {N_minus} modes")

# Summary
print(f"\n{'=' * 70}")
print("SUMMARY: N₋ (time-antisymmetric) at each level")
print(f"{'=' * 70}")
N_minus_vals = []
N_plus_vals = []
for p, name in zip(levels, names):
    B = BrandtModule(p)
    W = B.hecke_matrix(p)
    n = W.nrows()
    W_eigs = W.eigenvalues()
    nm = sum(1 for e in W_eigs if e == -1)
    np_ = sum(1 for e in W_eigs if e == 1)
    N_minus_vals.append(nm)
    N_plus_vals.append(np_)
    print(f"  p={p:3d} ({name:8s}): N₊={np_:2d}, N₋={nm:2d}")

print(f"\n  N₋ values: {N_minus_vals}")
print(f"  Framework: σ₁^(b)=2, Z_B=6, S=5, β₀=11")
print(f"  Match: {N_minus_vals == [2, 6, 5, 11]}")

print(f"\n  N₊ values: {N_plus_vals}")
print(f"  Framework: N₊=13, β₀=11, h(E₇)=18, h(E₇)=18")
print(f"  Match: {N_plus_vals == [13, 11, 18, 18]}")

print(f"\n  N₊ + N₋ = H(p): {[N_plus_vals[i]+N_minus_vals[i] for i in range(4)]}")
print(f"  Σ N₋ = {sum(N_minus_vals)} = σ₁^(b)+Z_B+S+β₀ = 2+6+5+11 = {2+6+5+11}")
print(f"  = 2Z_A = 24 = dim(Leech)? {sum(N_minus_vals) == 24}")

print(f"\n  TIME MIRROR READING:")
print(f"  If W is time reversal, then N₋ counts time-antisymmetric modes.")
print(f"  Total time-antisymmetric across tower: {sum(N_minus_vals)} = 2Z_A = 24")
print(f"  Total time-symmetric across tower: {sum(N_plus_vals)} = {sum(N_plus_vals)}")
print(f"  = 84 - 24 = 60 = |A₅| = n_c·σ₁·S? {sum(N_plus_vals) == 60}")

print(f"\n{'=' * 70}")
