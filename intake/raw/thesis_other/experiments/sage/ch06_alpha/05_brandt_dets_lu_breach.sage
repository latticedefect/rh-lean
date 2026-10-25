# =============================================================================
# 05_brandt_dets_lu_breach.sage
#
# THE BRANDT DET WALL, BREACHED AT ALL FRAMEWORK LEVELS (Sage receipt for the
# Framework/Brandt/BrandtDet{167,197,263,349}.lean files).
#
# det B₂(p) for the framework primes is the cross-level data the framework reads off:
#   p=167 (vacuum):   det = -27   ->  |det| = 27 = n_c³ = dim J₃(𝕆)
#   p=197 (electron): det = 156
#   p=263 (muon):     det = 57
#   p=349 (tau):      det = 48
#   and  det B(349)/det B(197) = 48/156 = 4/13 = sin²θ₁₂  (PMNS, Brandt/PMNSAngle.lean).
#
# Lean's Matrix.det is the n!-term Leibniz sum (n up to 29 -> 29! ~ 8.8e30 terms),
# unevaluable by native_decide -- the det wall (Brandt/WalkCountsToDeterminant.lean left
# det B₂(167) as open:fl-equals-det-bridge). This script provides the LU data that lets
# Lean PROVE each det with NO permutation sum:
#
#   det B = sign(σ) · det(Bperm) = sign(σ) · det(L·U) = sign(σ) · (det L · det U)
#         = sign(σ) · (1 · ∏Uᵢᵢ),
#
# where Bperm = B.submatrix σ id is B with rows permuted by σ (a product of transpositions,
# chosen so Bperm admits a no-pivot LU = L·U). Lean checks L·U = Bperm (native_decide, a
# PRODUCT), the triangular diagonals (∏Uᵢᵢ, det L = 1), and sign σ (Equiv.Perm.sign).
# This file emits/verifies the L, U, σ those proofs use.
# =============================================================================

def transpositions(pi):
    n=len(pi); arr=list(range(n)); pos={i:i for i in range(n)}; sw=[]
    for i in range(n):
        if arr[i]!=pi[i]:
            j=pos[pi[i]]; arr[i],arr[j]=arr[j],arr[i]; pos[arr[i]]=i; pos[arr[j]]=j; sw.append((i,j))
    return sw

targets = {167:-27, 197:156, 263:57, 349:48}
allpass = True
for p in [167,197,263,349]:
    B = matrix(QQ, BrandtModule(p).hecke_matrix(2)); n = B.nrows(); d = B.det()
    P, L, U = B.LU(); Bperm = P.transpose() * B
    pi = [next(j for j in range(n) if P[j,i]==1) for i in range(n)]
    prodU = prod(U[i,i] for i in range(n)); detP = P.det(); sw = transpositions(pi)
    # gates
    g_lu   = (L*U == Bperm)
    g_perm = all(Bperm[i] == B[pi[i]] for i in range(n))
    g_detL = all(L[i,i]==1 for i in range(n)) and all(L[i,j]==0 for i in range(n) for j in range(n) if j>i)
    g_detU = all(U[i,j]==0 for i in range(n) for j in range(n) if i>j)
    g_det  = (detP * prodU == d == targets[p])
    ok = g_lu and g_perm and g_detL and g_detU and g_det
    allpass = allpass and ok
    print("p=%3d  n=%2d  det=%4d  ∏Uᵢᵢ=%5s  sign σ=%2d  #swaps=%2d  | LU %s perm %s L-tri %s U-tri %s det %s"
          % (p, n, d, prodU, detP, len(sw), g_lu, g_perm, g_detL, g_detU, g_det))

# PMNS cross-level ratio
print()
print("det B(349)/det B(197) = 48/156 =", QQ(48)/QQ(156), "= sin²θ₁₂ (PMNS)")
assert QQ(48)/QQ(156) == QQ(4)/QQ(13)
assert allpass
print()
print("PASS: det B₂(p) breached via LU for p ∈ {167,197,263,349}, no permutation sum.")
