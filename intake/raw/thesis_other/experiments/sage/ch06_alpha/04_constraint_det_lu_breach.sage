# =============================================================================
# 04_constraint_det_lu_breach.sage
#
# THE DET WALL, BREACHED (Sage receipt for Framework/Alpha/ConstraintDetBreached.lean).
#
# The universal 8-constraint matrix A (Chapter 6 §6.4) has det A = -768 = -|2O|·σ₁²,
# the forcing determinant of the α vacuum digits. Lean's Matrix.det is the 8! = 40320-term
# Leibniz permutation sum, which native_decide cannot evaluate (the "det wall",
# Alpha/DetAForcedMatrix.lean, Brandt/WalkCountsToDeterminant.lean). This script computes
# the LU data that lets Lean PROVE det A = -768 with no permutation sum:
#
#   det A = -det(A')            (A' = A with rows 0,5 swapped; one transposition, sign -1)
#         = -det(L·U)           (A' = L·U, no-pivot LU of the swapped matrix)
#         = -(det L · det U)
#         = -(1 · prod U_ii)    (L unit-lower-tri so det L = 1; U upper-tri)
#         = -(1 · 768) = -768.
#
# Lean checks L·U = A' (native_decide on a matrix PRODUCT, which it CAN do), the diagonal
# products (native_decide), the triangularity (fin_cases), and the single-swap sign
# (Equiv.Perm.sign_swap). This file is the artifact those L, U entries come from.
# =============================================================================

A = matrix(QQ, [
  [ 1,  1,  1,  1,  1,  1,  1,  1],   # g(1)
  [-1,  1, -1,  1, -1,  1, -1,  1],   # g(-1)
  [ 1,  2,  3,  4,  5,  6,  7,  8],   # g'(1)
  [ 1, -2,  3, -4,  5, -6,  7, -8],   # g'(-1)
  [ 0, -1,  0,  1,  0, -1,  0,  1],   # Re g(i)
  [ 1,  0, -1,  0,  1,  0, -1,  0],   # Im g(i)
  [ 1,  0,  0,  1,  0,  0,  1,  0],   # mod3_1
  [ 0,  1,  0,  0,  1,  0,  0,  1]])  # mod3_2
n = 8
print("det A (Sage) =", A.det())

# leading principal minors: 5th vanishes -> no no-pivot LU; one transposition fixes it.
print("leading principal minors:", [A[:k,:k].det() for k in range(1, n+1)])

# single transposition (rows 0,5) -> no-pivot Doolittle LU of the swapped matrix
Ap = A.with_swapped_rows(0, 5)
L = matrix(QQ, n, n); U = matrix(QQ, n, n)
for i in range(n): L[i, i] = 1
for i in range(n):
    for j in range(i, n):
        U[i, j] = Ap[i, j] - sum(L[i, k] * U[k, j] for k in range(i))
    for j in range(i + 1, n):
        L[j, i] = (Ap[j, i] - sum(L[j, k] * U[k, i] for k in range(i))) / U[i, i]

prodU = prod(U[i, i] for i in range(n))
print("L*U == A' (rows 0,5 swapped):", L * U == Ap)
print("L unit-lower-tri:", all(L[i,i]==1 for i in range(n)) and all(L[i,j]==0 for i in range(n) for j in range(n) if j>i))
print("U upper-tri:", all(U[i,j]==0 for i in range(n) for j in range(n) if i>j))
print("prod U_ii =", prodU, " -> det A' = 1 * prod U_ii =", prodU)
print("det A = -det A' =", -prodU)

# --- GATES ---
assert A.det() == -768
assert L * U == Ap
assert prodU == 768
assert -prodU == A.det()
print()
print("PASS: det A = -768 via LU (single swap rows 0,5), no permutation sum.")
print("      L, U entries are the artifact used by ConstraintDetBreached.lean.")

# emit L, U for the Lean !![...] literals (so the Lean matches this receipt exactly)
print("=== L ===");
for i in range(n): print(L[i].list())
print("=== U ===")
for i in range(n): print(U[i].list())
