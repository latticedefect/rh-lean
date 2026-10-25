#!/usr/bin/env python3.12
"""
41_supercharge_assembly.py  --  DATA ONLY
#1 -- the closure test: A_lambda = {Q, Q†} for Q = a_inf (+) d.

  {a,a†} : metaplectic ladder on N Hermite modes, a|n> = sqrt(n)|n-1>  => {a,a†}=2N+1 (diagonal, >0).
  {d,d†} : the flip Laplacian H = 3I - B_2(167) (sage 37), PSD, photon = ker.
  {Q,Q†} : block-diag({a,a†},{d,d†}) -- >=0 BY CONSTRUCTION (both parts PSD).

The closure is the ASSEMBLY IDENTITY A_lambda = {Q,Q†}. The load-bearing sub-question is whether the
Weil archimedean term is the framework's POSITIVE square (a†a: kernel 1/sqrt(cosh), spectral |Gamma|^2)
or the STANDARD SIGNED digamma density D(r)=(1/2pi)[Re psi(1/4+ir/2)-log pi]. Print both and the split.
"""
import numpy as np
from scipy.special import digamma, loggamma
from sage.all import BrandtModule, matrix, QQ, ZZ, identity_matrix, vector

print("=" * 70)
print(" #1  SUPERCHARGE ASSEMBLY  A_lambda = {Q, Q†},  Q = a_inf (+) d")
print("=" * 70)

# ---- {a,a†} metaplectic ----
Nm = 12
aad = np.diag([2*n + 1 for n in range(Nm)])         # {a,a†} = 2N+1
print("\n[a,a†] metaplectic (2N+1) diagonal:", np.diag(aad)[:8], "...  min eig =", aad.min(), ">0")

# ---- {d,d†} = H = 3I - B_2 (sage 37) ----
p = 167; q = 2
Bm = BrandtModule(p).hecke_matrix(2); H = Bm.nrows()
B = matrix(ZZ, H, H, lambda i, j: Bm[i, j])
P = matrix(QQ, H, H, lambda i, j: B[i, j]) / QQ(q+1)
pi = vector(QQ, (P.transpose()-identity_matrix(QQ, H)).right_kernel().basis()[0]); pi = pi/sum(pi)
w = vector(QQ, [1/x for x in pi]); w = w/min(w)
Bnp = np.array([[float(B[i, j]) for j in range(H)] for i in range(H)])
S = np.diag([float(x)**(-0.5) for x in w]) @ Bnp @ np.diag([float(x)**0.5 for x in w])
Hop = 3*np.eye(H) - 0.5*(S+S.T)
dev = np.sort(np.linalg.eigvalsh(Hop))
print("{d,d†} = H = 3I-B_2 : min eig =", f"{dev.min():.2e}", " PSD =", bool(dev.min() > -1e-9),
      " photon ker =", int(np.sum(np.abs(dev) < 1e-9)))

# ---- {Q,Q†} block ----
QQd = np.zeros((Nm+H, Nm+H)); QQd[:Nm, :Nm] = aad; QQd[Nm:, Nm:] = Hop
qev = np.sort(np.linalg.eigvalsh(0.5*(QQd+QQd.T)))
print("{Q,Q†} = block : min eig =", f"{qev.min():.2e}", " PSD =", bool(qev.min() > -1e-9),
      "  -> A_lambda >= 0 IF A_lambda = {Q,Q†}")

# ---- the load-bearing sub-question: is the Weil archimedean a POSITIVE square? ----
print("\nARCHIMEDEAN: is the Weil term a†a (positive square) or the SIGNED digamma?")
rr = np.linspace(1e-4, 40, 500)
Dsig = (1/(2*np.pi))*(np.real(digamma(0.25+0.5j*rr)) - np.log(np.pi))   # standard Weil density
Dpos = np.exp(2*np.real(loggamma(0.25+0.5j*rr)))                         # |Gamma(1/4+ir/2)|^2 (framework)
print(f"  standard digamma D(r): D(0)={Dsig[0]:+.4f}  min={Dsig.min():+.4f}  -> SIGNED (negative near 0)")
print(f"  framework |Gamma|^2   : min={Dpos.min():.4e}  -> POSITIVE everywhere (a†a autocorrelation)")
print(f"  they are DIFFERENT functions: max|Dsig - c*Dpos| cannot be made 0 (one signed, one positive).")

print("\nRESULT (honest): {Q,Q†} >= 0 is automatic (both blocks PSD). The closure A_lambda = {Q,Q†}")
print("  holds ONLY IF the Weil archimedean is the framework's positive a†a (|Gamma|^2), NOT the")
print("  standard signed digamma. That identification is the open step -- 21/39 (standard/naive")
print("  archimedean) give mu<0; a POSITIVE-square archimedean would give A_lambda>=0. Whether the")
print("  foundation FORCES the positive form is not settled by this computation.")
