import numpy as np
from numpy.polynomial.legendre import leggauss
from mpmath import log as mlog
L = float(mlog(3))
xw, ww = leggauss(300); w = xw*L/2; wq = ww*L/2; u = 2*w/L
f = (1 - u*u)**3*(1 + 3*u*u); q = (1 - u*u)**3
h = f - (np.sum(f*np.exp(-w/2)*wq)/np.sum(q*np.exp(-w/2)*wq))*q
D = w[:, None] - w[None, :]
print("M0(h) =", np.sum(h*np.exp(-w/2)*wq))
print("photon form  =", (h*wq) @ (np.cosh(D/2)) @ (h*wq))
print("dipole form  =", (h*wq) @ (D*np.sinh(D/2)) @ (h*wq))
print("control t^2 cosh form =", (h*wq) @ (D**2*np.cosh(D/2)) @ (h*wq))
