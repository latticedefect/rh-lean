# Rational surrogate of the golden row count: alpha_r >= phi/2, cM_r <= 1/phi (both make the bound worse).
R.<d, y> = QQ[]
al = QQ(40451)/50000; cM = QQ(309)/500; c = QQ(2)/9; m = QQ(1)/10000
s0 = QQ(8741)/10000; b = QQ(1)/8
ell = 4*(QQ(11)/12 - s0); lx = (1 - ell - b)/2; h = 1 + ell - lx; C0 = -1 + lx/2 - b/12 + h; cd = (3 - 4*lx - 2*b)/2
x = QQ(1)/2 - y
a1 = 1 - 2*cM*x; s1 = 2 - 4*c*x; den = a1 + s1; pw = a1*s1
J = (al - d)*den + d*pw
Poly = 2*J*(-C0 - cd*d - ell*d*x - m) + h*(2*J*d - (al - d)*d*pw)
# min over the box [0, al] x [0, 1/2], numerically
# Bernstein coefficients on the box, degree (nd, ny) with elevation
# linear branch d in [al, 5/6]: E = C0 + cd d + ell d x - h d  (R = 1 - d)
Ry.<Y> = QQ[]
A = Ry(Poly.coefficient({d: 2}).subs(y=Y)); B = Ry(Poly.coefficient({d: 1}).subs(y=Y)); C = Ry(Poly.coefficient({d: 0}).subs(y=Y))
Dl = 4*A*C - B^2
