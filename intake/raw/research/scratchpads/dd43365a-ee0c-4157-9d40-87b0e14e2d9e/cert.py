import sympy as sp
d,y=sp.symbols('delta y')
R_=sp.Rational
den=(37+34*y)/18; pw=(7+18*y+8*y**2)/9; J=(R_(5,6)-d)*den+d*pw
Rb=1-R_(5,6)+(R_(5,6)-d)*(1+d*pw/(2*J))
lx,ly,ell,h=R_(27,80),R_(41,80),R_(3,20),R_(13,16)
th=R_(41500,48000)
def sE(a,dd,R,q): return lx*(R_(1,2)-R_(17,50))+a+R_(17,50)-1-a*ly-dd*R_(17,50)+dd*R+dd*(a-R_(1,2))+ell*(R_(17,50)-R_(1,2)+q)
c=-R_(5,6)+lx/3+ell/6
print("c =",c, " lx/2-c =",lx/2-c, "=",(lx/2-c)*48000,"/48000;  lx+ly+ell =",lx+ly+ell, " 1+ell-lx =",1+ell-lx)
E=sE((1+d)/2,h,Rb,(R_(1,2)-y)*d)-(th+c)
for m in [R_(1,100),R_(1,200),R_(1,250)]:
    P=sp.expand(sp.cancel(2*J*(-E-m)))
    Pd=sp.Poly(P,d)
    print("m=",m,"deg in delta:",Pd.degree())
    A,B,C=[sp.expand(Pd.coeff_monomial(d**k)) for k in (2,1,0)]
    disc=sp.expand(4*A*C-B**2)
    print("  A =",A); print("  B =",B); print("  C =",C); print("  4AC-B^2 =",disc)
    import numpy as np
    ys=np.linspace(0,0.5,501)
    fA=sp.lambdify(y,A); fD=sp.lambdify(y,disc)
    print("  min A on [0,1/2]:",min(fA(v) for v in ys)," min 4AC-B^2:",min(fD(v) for v in ys))
