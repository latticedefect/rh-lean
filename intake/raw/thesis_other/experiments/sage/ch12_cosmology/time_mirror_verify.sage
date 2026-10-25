"""
Verify the time-mirror decomposition underlying Ch12 §12.1.3b.

For each level p in {167, 197, 263, 349}:
  - W := hecke_matrix(p) on BrandtModule(p); check W^2 scalar, eigenvalues
  - T2 := hecke_matrix(2); check [W, T2] = 0
  - split T2 spectrum by W-eigenvalue; count N+ (W=+1), N- (W=-1)
  - at p=167, report whether the W=-1 eigenvalues are the golden pair
  - tower sums: sum N-, sum N+, sum (N+ - N-)

Data only.
2026-06-25
"""

from sage.all import *

phi = (1 + sqrt(5)) / 2
golden_pair = [float(1/phi), float(-phi)]  # 0.618..., -1.618...

levels = [167, 197, 263, 349]
names = ["vacuum", "electron", "muon", "tau"]

Nplus_all = []
Nminus_all = []

print("=" * 70)
print("TIME-MIRROR VERIFICATION: W and T2 co-diagonalization")
print("=" * 70)

for p, nm in zip(levels, names):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    W = B.hecke_matrix(p)
    n = T2.nrows()

    # Is W an involution? W^2 = c*I ?
    W2 = W * W
    is_scalar = W2 == W2[0, 0] * matrix.identity(QQ, n)
    # commutator
    comm = (W * T2 - T2 * W)
    commute = comm == 0

    # W eigenvalues (should be +/-1 if involution)
    W_eigs = W.change_ring(RDF).eigenvalues()
    W_eigs = sorted([float(e.real_part()) if hasattr(e, 'real_part') else float(e)
                     for e in W_eigs])

    print(f"\n--- p = {p} ({nm}), dim = {n} ---")
    print(f"  W^2 scalar?  {is_scalar}   (W^2[0,0] = {W2[0,0]})")
    print(f"  [W, T2] = 0? {commute}")
    print(f"  W eigenvalues: {['%.3f' % e for e in W_eigs]}")

    # Split T2 spectrum by W-eigenspace.
    # W is symmetric-diagonalizable over QQ since it's an involution on a
    # module with a Hecke-invariant inner product; use kernels of W -/+ I.
    Vp = (W - matrix.identity(QQ, n)).right_kernel()
    Vm = (W + matrix.identity(QQ, n)).right_kernel()
    Nplus = Vp.dimension()
    Nminus = Vm.dimension()
    Nplus_all.append(Nplus)
    Nminus_all.append(Nminus)

    # restrict T2 to each W-eigenspace, get its eigenvalues
    def restrict_eigs(Vsub):
        if Vsub.dimension() == 0:
            return []
        Bm = Vsub.basis_matrix().change_ring(RDF)
        # T2 restricted: (Bm T2 Bm^T)(Bm Bm^T)^{-1}  for non-orthonormal basis
        G = Bm * Bm.transpose()
        M = Bm * T2.change_ring(RDF) * Bm.transpose()
        R = G.inverse() * M
        return sorted([float(e.real_part()) if hasattr(e, 'real_part') else float(e)
                       for e in R.eigenvalues()])

    eigs_plus = restrict_eigs(Vp)
    eigs_minus = restrict_eigs(Vm)

    print(f"  N+ (W=+1) = {Nplus}, N- (W=-1) = {Nminus}")
    print(f"  T2 | W=-1 : {['%.4f' % e for e in eigs_minus]}")

    if p == 167:
        match = (sorted(['%.3f' % e for e in eigs_minus]) ==
                 sorted(['%.3f' % e for e in golden_pair]))
        print(f"  golden pair {['%.3f' % e for e in sorted(golden_pair)]} "
              f"== W=-1 sector? {match}")

print("\n" + "=" * 70)
print("TOWER SUMS")
print("=" * 70)
print(f"  N+ per level: {Nplus_all}   sum = {sum(Nplus_all)}")
print(f"  N- per level: {Nminus_all}   sum = {sum(Nminus_all)}")
diffs = [Nplus_all[i] - Nminus_all[i] for i in range(len(levels))]
print(f"  (N+ - N-) per level: {diffs}   sum = {sum(diffs)}")
print(f"\n  claim sum N- = 24 (dim Leech): {sum(Nminus_all) == 24}")
print(f"  claim sum N+ = 60 (|A_5|):     {sum(Nplus_all) == 60}")
print(f"  claim sum (N+ - N-) = 36 (n0'): {sum(diffs) == 36}")
print("=" * 70)
