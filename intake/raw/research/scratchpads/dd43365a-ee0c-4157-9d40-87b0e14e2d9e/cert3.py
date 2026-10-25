import sympy as sp, numpy as np
d,y,q,dd=sp.symbols('delta y q dd'); R_=sp.Rational
den=(37+34*y)/18; pw=(7+18*y+8*y**2)/9; J=(R_(5,6)-d)*den+d*pw
Rb=1-R_(5,6)+(R_(5,6)-d)*(1+d*pw/(2*J))
def sE(a,D,R,q,lx,ly,ell): return lx*(R_(1,2)-R_(17,50))+a+R_(17,50)-1-a*ly-D*R_(17,50)+D*R+D*(a-R_(1,2))+ell*(R_(17,50)-R_(1,2)+q)
ell=R_(31,200); h=R_(13,16); lx=1+ell-h; ly=h-2*ell; b=ly-lx; M=lx+ly; th=R_(83,96); z0=R_(1,6)
c=-R_(5,6)+lx/3+ell/6
print("lx",lx,"ly",ly,"b",b,"c",c,"theta+c",th+c,"lx/2",lx/2)
print("photon low 1-z0 h =",1-z0*h,"==th:",1-z0*h==th, " penalty (M+ell-1)/2 =",(M+ell-1)/2," marked (1+3ell-2M)/8 =",(1+3*ell-2*M)/8)
print("gram l_y-11b/6 - 1/12 =",ly-11*b/6-R_(1,12)," supply 37ell-7h =",37*ell-7*h," small rows l_y/2 - h(17/50-1/6) =",ly/2-h*(R_(17,50)-z0)," central th-h =",th-h)
E=sE((1+d)/2,h,Rb,(R_(1,2)-y)*d,lx,ly,ell)-(th+c)
f=sp.lambdify((d,y),E); D_,Y_=np.meshgrid(np.linspace(0,5/6,801),np.linspace(0,.5,401)); print("balanced max *48000:",f(D_,Y_).max()*48000)
for m in [R_(1,500),R_(1,1000)]:
    P=sp.expand(sp.cancel(2*J*(-E-m))); Pd=sp.Poly(P,d); A,B,C=[sp.expand(Pd.coeff_monomial(d**k)) for k in (2,1,0)]
    D4=sp.expand(4*A*C-B**2); print("m",m,"deg",Pd.degree()); print("  A=",A); print("  B=",B); print("  C=",C); print("  D=",D4)
print("high",sp.expand(sE((1+d)/2,h,1-d,q,lx,ly,ell)-(th+c)))
print("floor",sp.expand(sE(R_(51,100),h,1,q,lx,ly,ell)-(th+c)))
print("intermediate",sp.expand(sE((1+d)/2,dd,R_(76,75)-2*d/3,q,lx,ly,ell)-(th+c)))
