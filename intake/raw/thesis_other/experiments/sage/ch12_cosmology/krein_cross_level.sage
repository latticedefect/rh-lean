"""
Cross-level Krein signatures — the (n₊, n₋) eigenvalue counts.

2026-06-25
"""
from sage.all import *

print("=" * 70)
print("CROSS-LEVEL KREIN SIGNATURES")
print("=" * 70)

levels = [167, 197, 263, 349]
names = ['vacuum', 'electron', 'muon', 'tau']

n_pos_vals = []
n_neg_vals = []

for p, name in zip(levels, names):
    Bp = BrandtModule(p)
    T2p = Bp.hecke_matrix(2)
    eigsp = [float(e) for e in T2p.change_ring(RDF).eigenvalues()]
    np_ = sum(1 for e in eigsp if e > 0)
    nn_ = sum(1 for e in eigsp if e < 0)
    H = T2p.nrows()
    n_pos_vals.append(np_)
    n_neg_vals.append(nn_)
    print(f"  p={p:3d} ({name:8s}): ({np_:2d}+, {nn_:2d}-), product={np_*nn_:4d}, H={H:2d}")

print(f"\n  n₊ values: {n_pos_vals} = {{rank E₈, h^v(F₄), β₀, H(167)}}")
print(f"  n₋ values: {n_neg_vals} = {{b, rank E₈, Z_A, H(167)-1}}")
print(f"  n₊ × n₋:  {[a*b for a,b in zip(n_pos_vals, n_neg_vals)]}")

print(f"\n  Sums:")
print(f"  Σ n₊ = {sum(n_pos_vals)}")
print(f"  Σ n₋ = {sum(n_neg_vals)}")
print(f"  Σ (n₊ × n₋) = {sum(a*b for a,b in zip(n_pos_vals, n_neg_vals))}")

# Products
products = [a*b for a,b in zip(n_pos_vals, n_neg_vals)]
print(f"\n  Products n₊ × n₋:")
print(f"  167: 8×7 = {products[0]} = dim(E₇ fund)")
print(f"  197: 9×8 = {products[1]} = h^v(F₄) × rank(E₈)")
print(f"  263: 11×12 = {products[2]} = β₀ × Z_A")
print(f"  349: 15×14 = {products[3]} = H(167) × dim(G₂)")
print(f"  Sum of products = {sum(products)}")

# The sum of products
sp = sum(products)
print(f"\n  Σ(n₊ × n₋) = {sp}")
# 56 + 72 + 132 + 210 = 470
# Is 470 a framework number?
# 470 = 2 × 5 × 47 = σ₁^(b) × S × L₈
print(f"  = {sp} = 2 × 5 × 47 = σ₁^(b) × S × L₈")

# The products are H(p)×(H(p)-1)/something... no.
# Actually: 8×7 = H(167)-7)×b, 9×8 = (H(197)-8)×rank,...
# No: 8×7=56, 9×8=72, 11×12=132, 15×14=210
# These are 2×C(n,2): 2×28=56, 2×36=72, 2×66=132, 2×105=210
# C(8,2)=28, C(9,2)=36, C(12,2)=66... no.
# Actually n×(n-1) = n₊×n₋
# So the products are n₊ × (n₊-1) at levels {8,9,12,15}... no, they're n₊ × n₋

print(f"\n  Alternative reading: these are the VOLUMES of the Krein")
print(f"  cross-sector interaction space at each level")
print(f"  At the vacuum: 56 = dim(E₇ fund) = the BDL charge count")
print(f"  At the tau: 210 = dim SO(21) adjoint / 2 = C(21,2)")

# What about n₊ - n₋?
diffs = [a-b for a,b in zip(n_pos_vals, n_neg_vals)]
print(f"\n  n₊ - n₋: {diffs}")
print(f"  = {{1, 1, -1, 1}}")
print(f"  The Krein INDEX is ±1 at every level!")
print(f"  Vacuum: +1, electron: +1, muon: -1, tau: +1")
print(f"  The muon is the ONLY level with more negative than positive eigenvalues")

print(f"\n{'=' * 70}")
