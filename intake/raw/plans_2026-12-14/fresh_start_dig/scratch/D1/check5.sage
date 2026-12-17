from sage.all import *
import numpy as np, scipy.linalg as sl
B = np.array(BrandtModule(167).hecke_matrix(2).change_ring(QQ), dtype=float)
print("asymmetric entries:", int(np.sum(np.abs(B-B.T)>0)))
U = sl.expm(-1j*B*1.0)
print("||U U^dag - I|| (standard inner product, t=1):", np.linalg.norm(U@U.conj().T - np.eye(15)))
# mass-symmetrised
# Eichler weights: find positive left eigenvector m with m_i B_ij = m_j B_ji
w,v = np.linalg.eig(B.T)
m = np.real(v[:, np.argmin(np.abs(w-3))]); m = m/m.sum()
S = np.diag(np.sqrt(m)) @ B @ np.diag(1/np.sqrt(m))
print("symmetrised asym norm:", np.linalg.norm(S-S.T))
print("weights*83/6 :", np.round(m*83/6*1.0/ (1/ (m.min()))*m.min(),4))
print("relative weights (1/m normalised):", np.round((1/m)/ (1/m).min(),3))
