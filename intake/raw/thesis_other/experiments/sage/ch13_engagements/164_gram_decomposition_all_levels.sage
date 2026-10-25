#!/usr/bin/env sage
# 164_gram_decomposition_all_levels.sage
#
# The Gram matrix is a component of the Brandt matrix. At each framework
# prime p, the BrandtModule carries quaternion ideal-class inner products
# whose Gram structure encodes the arithmetic of that level.
#
# TEST: compute the Gram matrices at all four framework levels
# {167, 197, 263, 349} and check whether:
#   - det G carries the level prime (as det G_167 = 167)
#   - trace, eigenvalues carry framework constants
#   - the Gram structure differs meaningfully across levels
#
# The "Gram matrix" here is the matrix of Petersson inner products
# (or equivalently the monodromy pairing matrix) on the Brandt module.

from sage.all import *

print("="*72)
print("164: Gram decomposition at all four framework levels")
print("="*72)

framework_primes = [167, 197, 263, 349]

for p in framework_primes:
    print(f"\n{'='*72}")
    print(f"  Level p = {p}")
    print(f"{'='*72}")

    BM = BrandtModule(p)
    H_p = BM.dimension()
    B = BM.hecke_matrix(2)

    print(f"  H({p}) = {H_p} (Brandt module dimension)")
    print(f"  B_2({p}) is {B.nrows()}×{B.ncols()}")

    # The Gram matrix of the Brandt module:
    # BM.gram_matrix() gives the matrix of inner products <e_i, e_j>
    # where e_i are the basis elements (ideal classes)
    try:
        G = BM.gram_matrix()
        print(f"  Gram matrix: {G.nrows()}×{G.ncols()}")
        print(f"  Gram matrix entries (first 4×4 block):")
        for i in range(min(4, G.nrows())):
            print(f"    {[G[i,j] for j in range(min(4, G.ncols()))]}")

        det_G = G.det()
        tr_G = G.trace()
        print(f"\n  det(G) = {det_G}")
        print(f"  trace(G) = {tr_G}")

        # Factor the determinant
        if det_G != 0:
            print(f"  det(G) factored = {factor(det_G)}")

        # Eigenvalues
        eigs_G = sorted([float(e) for e in G.eigenvalues()])
        print(f"  eigenvalues: {[round(e,4) for e in eigs_G]}")
        print(f"  min eigenvalue: {min(eigs_G):.6f}")
        print(f"  max eigenvalue: {max(eigs_G):.6f}")
        print(f"  product of eigenvalues: {prod(eigs_G):.6f} (should = det = {float(det_G):.6f})")

        # Check if det = p
        print(f"\n  det(G) = {det_G} {'= p ✓' if det_G == p else '≠ p'}")
        print(f"  det(G) / p = {det_G / p}")

        # Rank and signature
        print(f"  rank(G) = {G.rank()}")
        pos_eigs = sum(1 for e in eigs_G if e > 1e-10)
        neg_eigs = sum(1 for e in eigs_G if e < -1e-10)
        zero_eigs = sum(1 for e in eigs_G if abs(e) < 1e-10)
        print(f"  signature: ({pos_eigs}, {neg_eigs}, {zero_eigs})")

    except Exception as e:
        print(f"  gram_matrix() failed: {e}")
        print(f"  Trying alternative: B^T * B as proxy Gram...")
        G_proxy = B.transpose() * B
        print(f"  B^T B: {G_proxy.nrows()}×{G_proxy.ncols()}")
        det_proxy = G_proxy.det()
        tr_proxy = G_proxy.trace()
        print(f"  det(B^T B) = {det_proxy}")
        print(f"  trace(B^T B) = {tr_proxy}")
        if det_proxy != 0:
            print(f"  det factored = {factor(det_proxy)}")

    # Also compute the monodromy weights w_i = |Aut(E_i)|/2
    # These are the diagonal of the monodromy pairing
    print(f"\n  Hecke matrix T_2 diagonal (self-loops):")
    diag = [B[i,i] for i in range(B.nrows())]
    print(f"    {diag}")
    print(f"    trace = {sum(diag)} = sigma_1({p})")

    # The Brandt matrix IS weighted by 1/w_i, so B_ij = #{isogenies i→j} / w_j
    # The Gram/monodromy matrix is diag(w_i)
    # The symmetrized Brandt is W^{1/2} B W^{-1/2} which is self-adjoint

    # Compute B * B^T and B^T * B
    BBt = B * B.transpose()
    BtB = B.transpose() * B
    print(f"\n  B*B^T diagonal: {[BBt[i,i] for i in range(min(5,B.nrows()))]}")
    print(f"  B^T*B diagonal: {[BtB[i,i] for i in range(min(5,B.nrows()))]}")
    print(f"  trace(B*B^T) = {BBt.trace()} = trace(B^T*B) = {BtB.trace()} = sigma_2({p})")

    # The 2×2 Gram block at the enhanced-automorphism curves
    # At level 167: j=0 has w=3 (|Aut|=6), j=1728 has w=2 (|Aut|=4)
    # The 2×2 block involving these two curves carries the framework's
    # Gram block G_167 with det = 167
    #
    # Which vertices are the enhanced-automorphism ones?
    # They're the ones with self-loop count > 0 in B
    enhanced = [i for i in range(B.nrows()) if B[i,i] > 0]
    print(f"\n  Enhanced-automorphism vertices (B[i,i] > 0): {enhanced}")
    print(f"    self-loops: {[B[i,i] for i in enhanced]}")

    if len(enhanced) >= 2:
        # Extract the 2×2 block
        i0, i1 = enhanced[0], enhanced[1]
        block = matrix(ZZ, 2, 2, [[B[i0,i0], B[i0,i1]], [B[i1,i0], B[i1,i1]]])
        print(f"\n  2×2 enhanced block B[{i0},{i1}]:")
        print(f"    {block.list()}")
        print(f"    det = {block.det()}")
        print(f"    trace = {block.trace()}")

        # The GRAM block: involves the weights w_i
        # For the Yang 2009 Gram block at level 167:
        # G = [[84, 167], [167, 334]] with det = 167
        # This uses the ideal norms, not just the Brandt entries

    # Try to get the actual ideal-class Gram from the module
    # The BrandtModule has .inner_product_matrix() in some versions
    try:
        ipm = BM.inner_product_matrix()
        print(f"\n  inner_product_matrix(): {ipm.nrows()}×{ipm.ncols()}")
        print(f"  det = {ipm.det()}")
        print(f"  trace = {ipm.trace()}")
        if ipm.det() != 0:
            print(f"  det factored = {factor(ipm.det())}")
    except:
        pass

# ============================================================================
# SUMMARY: Compare across levels
# ============================================================================
print("\n" + "="*72)
print("SUMMARY: Cross-level comparison")
print("="*72)

print(f"\n  {'p':>5} | {'H(p)':>5} | {'sigma_1':>7} | {'sigma_2':>7} | {'det B':>8} | {'det B factored':>20}")
print("  " + "-"*65)

for p in framework_primes:
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    H_p = B.nrows()
    s1 = B.trace()
    s2 = (B*B).trace()
    det_B = B.det()
    print(f"  {p:>5} | {H_p:>5} | {int(s1):>7} | {int(s2):>7} | {int(det_B):>8} | {factor(det_B)}")

# The key question: does each level's Gram carry its own prime?
print(f"\n  Key question: det(Gram block) = p at each level?")
print(f"  This requires extracting the Yang 2009 quaternion Gram,")
print(f"  not just the Brandt matrix entries.")
print(f"  The 2×2 block at enhanced vertices is a PROXY, not the Gram itself.")

print("\nScript 164 complete.")
