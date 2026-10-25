# Rational surrogate of the golden row count: alpha_r >= phi/2, cM_r <= 1/phi (both make the bound worse).
R.<d, y> = QQ[]
al = QQ(40451)/50000; cM = QQ(309)/500; c = QQ(2)/9; m = QQ(1)/10000
s0 = QQ(8741)/10000; b = QQ(1)/8
ell = 4*(QQ(11)/12 - s0); lx = (1 - ell - b)/2; h = 1 + ell - lx; C0 = -1 + lx/2 - b/12 + h; cd = (3 - 4*lx - 2*b)/2
print("geometry: ell =", ell, " h =", h, " C0 =", C0, " cd =", cd)
x = QQ(1)/2 - y
a1 = 1 - 2*cM*x; s1 = 2 - 4*c*x; den = a1 + s1; pw = a1*s1
J = (al - d)*den + d*pw
Poly = 2*J*(-C0 - cd*d - ell*d*x - m) + h*(2*J*d - (al - d)*d*pw)
print("Poly degree:", Poly.degree(), " (in d:", Poly.degree(d), ", in y:", Poly.degree(y), ")")
# min over the box [0, al] x [0, 1/2], numerically
import itertools
mn = min(Poly(dd, yy) for dd in [al*i/400 for i in range(401)] for yy in [QQ(j)/400 for j in range(201)])
print("min Poly on grid:", float(mn))
# Bernstein coefficients on the box, degree (nd, ny) with elevation
def bernstein_min(P, nd, ny):
    # substitute d = al*u, y = v/2 on [0,1]^2
    S.<u, v> = QQ[]
    Q = P(al*u, v/2)
    coeffs = {}
    for (i, j), cf in Q.dict().items(): coeffs[(i, j)] = cf
    mins = None
    for k in range(nd + 1):
        for l in range(ny + 1):
            val = sum(cf * binomial(k, i)/binomial(nd, i) * binomial(l, j)/binomial(ny, j)
                      for (i, j), cf in coeffs.items() if i <= k and j <= l)
            mins = val if mins is None or val < mins else mins
    return mins
for nd, ny in [(3, 2), (6, 4), (10, 6), (16, 8)]:
    bm = bernstein_min(Poly, nd, ny)
    print(f"  Bernstein degree ({nd},{ny}): min coefficient = {float(bm):+.3e}  {'ALL >= 0' if bm >= 0 else ''}")
# linear branch d in [al, 5/6]: E = C0 + cd d + ell d x - h d  (R = 1 - d)
for dd in [al, QQ(5)/6]:
    for yy in [0, QQ(1)/2]:
        E = C0 + cd*dd + ell*dd*(QQ(1)/2 - yy) - h*dd
        print(f"  linear branch d={float(dd):.5f} y={float(yy)}: E = {float(E):+.5f}")
print("---- complete the square in d")
Ry.<Y> = QQ[]
A = Ry(Poly.coefficient({d: 2}).subs(y=Y)); B = Ry(Poly.coefficient({d: 1}).subs(y=Y)); C = Ry(Poly.coefficient({d: 0}).subs(y=Y))
print("A(y) =", A); print("B(y) =", B); print("C(y) =", C)
Dl = 4*A*C - B^2
print("Delta(y) = 4AC - B^2 =", Dl, " degree", Dl.degree())
import numpy as np
ys = [QQ(j)/1000 for j in range(501)]
print("min A on [0,1/2]:", float(min(A(t) for t in ys)), " min Delta:", float(min(Dl(t) for t in ys)), " max Delta:", float(max(Dl(t) for t in ys)))
print("vertex d* = -B/2A range on [0,1/2]:", float(min(-B(t)/(2*A(t)) for t in ys)), float(max(-B(t)/(2*A(t)) for t in ys)))
print("real roots of Delta:", [float(r) for r in Dl.roots(RR, multiplicities=False)])
print("real roots of A:", [float(r) for r in A.roots(RR, multiplicities=False)])
print("---- Polya multiplier for Delta on y >= 0")
for N in range(0, 60):
    q = (1 + Y)^N * Dl
    if all(cf > 0 for cf in q.list()):
        print("N =", N, "makes all", len(q.list()), "coefficients positive"); break
else:
    print("no N < 60")
print("---- OpenAI row count at the same geometry, point (97/250, 0)")
dd, yy = QQ(97)/250, QQ(0)
xo = QQ(1)/2 - yy
den_o = (37 + 34*yy)/18; pw_o = (7 + 18*yy + 8*yy^2)/9; J_o = (QQ(5)/6 - dd)*den_o + dd*pw_o
Ro = 1 - QQ(5)/6 + (QQ(5)/6 - dd)*(1 + dd*pw_o/(2*J_o))
Eo = C0 + cd*dd + ell*dd*xo - h*(1 - Ro)
print("E_OpenAI(97/250, 0) at sigma0 = 8741/10000:", Eo, "=", float(Eo))
print("sqrt5 checks: 2.23608^2 =", float(QQ(223608)/100000)^2, "  2.236^2 =", float(QQ(2236)/1000)^2)
