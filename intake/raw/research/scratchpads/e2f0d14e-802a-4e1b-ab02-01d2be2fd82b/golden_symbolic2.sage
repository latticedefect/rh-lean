K.<r5> = QuadraticField(5); phi = (1 + r5)/2
P2.<d, x, s> = PolynomialRing(K); F = P2.fraction_field()
emb = [e for e in K.embeddings(RealField(80)) if e(r5) > 0][0]
def geometry(s):
    b = QQ(1)/8; ell = 4*(QQ(11)/12 - s); lx = (1 - ell - b)/2; h = 1 + ell - lx
    return ell, h, -1 + lx/2 - b/12 + h, (3 - 4*lx - 2*b)/2
def E(al, cM, c):
    ell, h, C0, cd = geometry(s)
    a1 = 1 - 2*cM*x; s1 = 2 - 4*c*x; D = a1 + s1; P = a1*s1; J = (al - d)*D + d*P
    return F(C0 + cd*d + ell*x*d) - F(h)*(d - F((al - d)*d*P)/F(2*J))
print("geometry check: E at x=0 written out (golden):")
Eg = E(phi/2, 1/phi, QQ(2)/9)
print("  ", Eg.subs(x=0))
for tname, target in [("OpenAI margin -49/440640", -QQ(49)/440640), ("margin 0", QQ(0))]:
    print("==", tname)
    for name, (al, cM, c) in {"OpenAI": (QQ(5)/6, QQ(1)/2, QQ(2)/9), "golden": (phi/2, 1/phi, QQ(2)/9)}.items():
        Ex = E(al, cM, c)
        best = None
        for xv in [0, QQ(1)/2]:
            Ef = Ex.subs(x=xv)
            res = (Ef - target).numerator().resultant(Ef.derivative(d).numerator(), d).univariate_polynomial()
            for f, _ in res.factor():
                for rt in f.change_ring(emb).roots(multiplicities=False):
                    if 0.84 < rt < 0.88:
                        print(f"  {name:7s} x={str(xv):3s} sigma0* = {rt:.15f}  from  {f}")
                        best = rt if best is None else max(best, rt)
        print(f"  {name:7s} -> boundary from the two fronts: {best:.15f}")
# interior check: max over full (d, x) region at the golden boundary, closed form, fine mesh
import numpy as np
al, cM, c = float(emb(phi/2)), float(emb(1/phi)), 2/9
def Enum(s0, dd, xx):
    ell = 4*(11/12 - s0); lx = (1 - ell - 1/8)/2; h = 1 + ell - lx; C0 = -1 + lx/2 - 1/96 + h; cd = (3 - 4*lx - 1/4)/2
    a1 = 1 - 2*cM*xx; s1 = 2 - 4*c*xx; D = a1 + s1; P = a1*s1; J = (al - dd)*D + dd*P
    R = np.where(dd < al, 1 - dd + (al - dd)*dd*P/(2*J), 1 - dd)
    return C0 + cd*dd + ell*xx*dd - h*(1 - R)
dd, xx = np.meshgrid(np.linspace(1/50, 5/6, 4001), np.linspace(0, 0.5, 1001))
for s0 in (0.873982, 0.874):
    Z = Enum(s0, dd, xx); i = np.unravel_index(np.argmax(Z), Z.shape)
    print(f"  golden closed form, sigma0={s0}: max E = {Z[i]:+.7f} at delta={dd[i]:.4f}, x={xx[i]:.4f}  (need <= -0.0001112)")
