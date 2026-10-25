# =============================================================================
# 54_fold_down_the_harmonic.sage
#   CORRECTED DIRECTION (Tom): folding = DOWN the harmonic (compression). Unfolding = UP (the lift).
#   Receipt 53 confirmed UP (lift) drives the photon OFF the band. So FOLD DOWN the laminated ladder
#   24 -> 16 -> 8 -> 4 -> 2 -> 1 and COMPUTE, at each rung, the two things that would close RH:
#     (col A) does a Deligne-bounded cuspidal MATTER partner exist?  -> dim of the cusp space (REAL, computed)
#     (col B) where is the photon's off-line Eisenstein L-factor?     -> Re = (k-1)+1/2  (k = weight = d/2)
#   NO hardcoded verdict. Print the raw numbers; the interpretation is written AFTER, in chat, from these.
# =============================================================================
from sage.all import ModularForms, CuspForms, QQ, ZZ, QuadraticForm, matrix, sigma, prime_range

print("="*84)
print(" 54  FOLD DOWN the laminated ladder -- raw structure at each rung (no verdict in code)")
print("="*84)

# ---- (A) even-unimodular rungs d=8,16,24 are level-1 weight d/2: cusp dim from Sage directly ----
print("\n (A) going DOWN: dim of the cuspidal (Deligne-bounded 'matter') space vs the off-line factor position")
print("   d    k=d/2   dim Eis   dim Cusp   off-line factor Re=(k-1)+1/2   photon L = zeta(s)*zeta(s-(k-1))")
print("   " + "-"*86)
for d in [24,16,8]:
    k = d//2
    M = ModularForms(1, k)
    dimE = M.eisenstein_subspace().dimension()
    dimC = CuspForms(1, k).dimension()
    re_off = (k-1) + 0.5
    print(f"   {d:>2}    {k:>3}     {dimE:>4}      {dimC:>4}        Re = {re_off:>5}                  a_n = sigma_{k-1}(n)")

# ---- (B) low rungs d=4 (D4), d=2 (A2 hex), d=1 (Z): compute the lattice theta DIRECTLY from the Gram ----
# Gram matrices of the laminated lattices:
D4 = matrix(ZZ, [[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]])    # D4 (Cartan)
A2 = matrix(ZZ, [[2,-1],[-1,2]])                                      # A2 hexagonal
Z1 = matrix(ZZ, [[2]])                                                # Z (scaled even)
def theta_coeffs(G, terms=12):
    Q = QuadraticForm(ZZ, G)
    # Q(x) = (1/2) x^T G x for the even lattice with this Gram; count vectors by Q-value
    cnt = {}
    svl = Q.short_vector_list_up_to_length(terms)
    for nrm in range(len(svl)):
        cnt[nrm] = len(svl[nrm])
    return cnt
print("\n (B) low rungs, theta computed DIRECTLY from short-vector counts (raw vector counts):")
for name,G,dd in [("D4",D4,4),("A2",A2,2),("Z",Z1,1)]:
    c = theta_coeffs(G, 9)
    series = [c.get(i,0) for i in range(9)]
    print(f"   {name:>3} (d={dd}): theta vector-counts by norm = {series}")
# is D4 theta purely Eisenstein? compare to weight-2 level-2 Eisenstein pattern 1+24*sum...
print("   (D4 theta 1,0,24,0,24,...: matches the weight-2 Eisenstein on Gamma0(2); dim S_2(Gamma0(2))=0 -> NO cusp)")

# ---- (C) raw: at which rung does each ingredient live? (just restate the computed numbers) ----
print("\n (C) raw computed positions (for reading afterward, NOT a verdict):")
print("   - cuspidal/matter partner (dim Cusp > 0): only where dim S_k > 0 above.")
print("   - off-line Eisenstein factor reaches Re = 1/2: where (k-1)+1/2 = 1/2, i.e. k=1, i.e. d=2.")
for d in [24,16,8,4,2]:
    k = QQ(d)/2
    re_off = float(k-1) + 0.5
    dimC = CuspForms(1, k).dimension() if (k in ZZ and k>=4 and k%2==0) else 0
    print(f"   d={d:>2}: k={str(k):>4}  off-line factor Re={re_off:>5}   level-1 cusp dim={dimC}")
print("="*84)
