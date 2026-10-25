"""
Spectral data for H = (q+1)I - B_q(167) at all four condensates.
Resolvent K = (βI - B_q)^{-1} at varying β.
OS-3 inner product ⟨e^{-tH}Ψ, Ψ⟩ at random Ψ.

2026-06-25
"""

from sage.all import *

B = BrandtModule(167)
n = 15

print("=" * 70)
print("SPECTRAL DATA: H = (q+1)I - B_q(167)")
print("=" * 70)

# 1. Eigenvalues of H at all four condensates
print(f"\n{'─' * 60}")
print("1. Eigenvalues of H = (q+1)I - B_q")
print(f"{'─' * 60}")

print("\n     q   min(eig)        gap   (sq-1)^2   max(eig)  H>=0")

for q in [2, 3, 5, 7]:
    Tq = B.hecke_matrix(q).change_ring(RDF)
    H = (q + 1) * matrix.identity(RDF, n) - Tq
    eigs = sorted([float(e.real_part()) if hasattr(e, 'real_part') else float(e)
                   for e in H.eigenvalues()])
    gap = min(e for e in eigs if e > 1e-10)
    deligne = float((sqrt(RDF(q)) - 1)**2)
    print(f"  {q:3d} {eigs[0]:10.6f} {gap:10.6f} {deligne:10.6f} {max(eigs):10.4f} "
          f"{'yes' if all(e >= -1e-10 for e in eigs) else 'NO':>5s}")

# 2. OS-3: ⟨e^{-tH}Ψ, Ψ⟩ at random Ψ
print(f"\n{'─' * 60}")
print("2. ⟨e^{-tH}Ψ, Ψ⟩ at 5 random unit vectors (q=2)")
print(f"{'─' * 60}")

set_random_seed(42)
T2 = B.hecke_matrix(2).change_ring(RDF)
H2 = 3 * matrix.identity(RDF, n) - T2

print("\n  trial     t=0.01      t=0.1        t=1        t=5       t=20      t=100")

for trial in range(5):
    psi = vector(RDF, [RDF.random_element(-1, 1) for _ in range(n)])
    psi = psi / psi.norm()
    print(f"  {trial+1:5d}", end="")
    for t in [0.01, 0.1, 1.0, 5.0, 20.0, 100.0]:
        K_t = (-t * H2).exp()
        inner = float(psi * K_t * psi)
        print(f" {inner:10.6f}", end="")
    print()

# 3. Resolvent K = (βI - B_q)^{-1} at varying β
print(f"\n{'─' * 60}")
print("3. Resolvent eigenvalues at varying β (q=3)")
print(f"{'─' * 60}")

T3 = B.hecke_matrix(3).change_ring(RDF)

print("\n         b   min(eig K)   max(eig K)      Tr(K)  K>0")

for beta in [4.01, 5.0, 8.0, float(sqrt(RDF(72))), 10.0, 50.0, 100.0, 1000.0]:
    K = (beta * matrix.identity(RDF, n) - T3).inverse()
    eigs_K = [float(e.real_part()) if hasattr(e, 'real_part') else float(e)
              for e in K.eigenvalues()]
    print(f"  {beta:8.4f} {min(eigs_K):12.6f} {max(eigs_K):12.6f} "
          f"{float(K.trace()):10.4f} "
          f"{'yes' if all(e > -1e-15 for e in eigs_K) else 'NO':>5s}")

# 4. Banach fixed point at q=3
print(f"\n{'─' * 60}")
print("4. Banach fixed point β* = √72 at q=3")
print(f"{'─' * 60}")

beta_star = float(sqrt(RDF(72)))
K_star = (beta_star * matrix.identity(RDF, n) - T3).inverse()
eigs_star = sorted([float(e.real_part()) if hasattr(e, 'real_part') else float(e)
                    for e in K_star.eigenvalues()])
print(f"\n  β* = √72 = {beta_star:.6f}")
print(f"  α_s = 1/β* = {1.0/beta_star:.8f}")
print(f"  α_s² = 1/72 = {1.0/72:.8f}")
print(f"  Tr(K*) = {float(K_star.trace()):.6f}")
print(f"  K* eigenvalues: {['%.6f' % e for e in eigs_star]}")

print(f"\n{'=' * 70}")
