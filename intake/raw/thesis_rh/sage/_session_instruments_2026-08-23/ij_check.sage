import numpy as np
R.<x,y,z> = PolynomialRing(QQ)
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
P9 = (QQ(10849624667)/1590258029, QQ(9492212801)/1590258029)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
phi = EllipticCurve_from_cubic(F+G,[8,-6,1],morphism=True)
E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
H = np.array([[float(RR(h)) for h in row] for row in Em.height_pairing_matrix(Qm, precision=150)])
# fit H ~ h*(I+J): h = <H, I+J>/<I+J,I+J>
IJ = np.eye(8)+np.ones((8,8))
h = float((H*IJ).sum()/(IJ*IJ).sum())
Rm = H - h*IJ
print("fitted h = %.4f" % h)
print("residual: max|.| = %.3f  rms = %.3f   (entries of H: diag~%.1f off~%.1f)" %
      (np.abs(Rm).max(), np.sqrt((Rm**2).mean()), H.diagonal().mean(), (H.sum()-np.trace(H))/56))
print("det(H) = %.4e ; predicted h^8*det(I+J) = %.4e (det I+J = 9)" % (np.linalg.det(H), 9*h**8))
print("residual row max |.|:", [round(float(np.abs(Rm[i]).max()),2) for i in range(8)])
print("(section index 7 = the ninth point P9)")
