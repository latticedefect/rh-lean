"""
40_test_operators.sage   --  DATA ONLY (no conclusions baked)
Test the candidate operators (plan #3, #5) at level 167.

  #5  Hashimoto non-backtracking edge operator: the TRUE Ihara Euler product.
      Ihara roots per eigenvalue: alpha+beta = lam, alpha*beta = q (|alpha|=|beta|=sqrt q, cuspidal).
      non-backtracking closed-walk counts N_k = sum_j (alpha_j^k + beta_j^k)  (Newton: p_k = lam p_{k-1} - q p_{k-2}).
      identity: log(1/det(I - Bu + q u^2 I)) = sum_k N_k u^k / k.  (fixes 38 §1's Tr(B^k) error)
  #3  H = 3I - B_2 = Q*Q >= 0 (graph Laplacian), photon = ker  (re-affirm 37).
"""
from sage.all import *
import numpy as np

p = 167; q = 2
Bm = BrandtModule(p).hecke_matrix(2)
H = Bm.nrows()
B = matrix(ZZ, H, H, lambda i, j: Bm[i, j])
evs = [float(e) for e in B.eigenvalues()]

print("=" * 72)
print(" CANDIDATE OPERATORS -- TEST (level 167)")
print("=" * 72)

# ── #5  Hashimoto: N_k = sum_j (alpha^k + beta^k), and the log-Euler identity ──
print("\n#5  HASHIMOTO NON-BACKTRACKING COUNTS  N_k = sum_j(alpha_j^k+beta_j^k);  log Z = sum N_k u^k/k")
print("-" * 66)
# Newton power sums per eigenvalue: p0=2, p1=lam, p_k = lam*p_{k-1} - q*p_{k-2}
KMAX = 12
N = [0.0] * (KMAX + 1)
for lam in evs:
    pkm2, pkm1 = 2.0, lam           # p_0, p_1
    N[1] += pkm1
    for k in range(2, KMAX + 1):
        pk = lam * pkm1 - q * pkm2
        N[k] += pk
        pkm2, pkm1 = pkm1, pk
print(f"  N_k (non-backtracking), k=1..8: {[round(N[k],1) for k in range(1,9)]}")
# verify log(1/det(I-Bu+qu^2 I)) = sum_k N_k u^k/k
u0 = 0.25
det_val = float(np.prod([1 - lam*u0 + q*u0**2 for lam in evs]))
lhs = -np.log(det_val)                                    # log(1/det)
rhs = sum(N[k]*u0**k / k for k in range(1, KMAX + 1))
print(f"  at u={u0}:  log(1/det) = {lhs:.8f}   sum_k N_k u^k/k = {rhs:.8f}   diff = {abs(lhs-rhs):.2e}")
print("  (compare 38 §1's wrong Tr(B^k): N_1=%d here vs Tr(B)=%d -- non-backtracking removes the self-loops)"
      % (int(round(N[1])), int(B.trace())))

# ── #3  H = 3I - B_2 = Q*Q >= 0, photon = ker  (re-affirm 37) ──────────────────
print("\n#3  H = 3I - B_2 = Q*Q >= 0  (graph Laplacian; photon = ker)")
print("-" * 66)
P = matrix(QQ, H, H, lambda i, j: B[i, j]) / QQ(q+1)
pi = vector(QQ, (P.transpose()-identity_matrix(QQ,H)).right_kernel().basis()[0]); pi=pi/sum(pi)
w = vector(QQ,[1/x for x in pi]); w=w/min(w)
Bnp=np.array([[float(B[i,j]) for j in range(H)] for i in range(H)])
S=np.diag([float(x)**(-0.5) for x in w])@Bnp@np.diag([float(x)**0.5 for x in w])
Hev=np.sort(np.linalg.eigvalsh(3*np.eye(H)-0.5*(S+S.T)))
print(f"  spec(H): min = {Hev.min():.2e}, max = {Hev.max():.4f};  PSD = {bool(Hev.min()>-1e-9)};"
      f"  photon zero modes = {int(np.sum(np.abs(Hev)<1e-9))}")

print("\n  (#2 prolate W_lambda -> gamma_n is script 23; running separately.)")
