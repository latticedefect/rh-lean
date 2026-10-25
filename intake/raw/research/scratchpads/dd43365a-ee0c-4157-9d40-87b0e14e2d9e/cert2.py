import sympy as sp
d,y,q,dd=sp.symbols('delta y q dd'); R_=sp.Rational
den=(37+34*y)/18; pw=(7+18*y+8*y**2)/9; J=(R_(5,6)-d)*den+d*pw
Rb=1-R_(5,6)+(R_(5,6)-d)*(1+d*pw/(2*J))
def sE(a,D,R,q,lx,ly,ell): return lx*(R_(1,2)-R_(17,50))+a+R_(17,50)-1-a*ly-D*R_(17,50)+D*R+D*(a-R_(1,2))+ell*(R_(17,50)-R_(1,2)+q)
th=R_(83,96)
# OpenAI geometry at θ=83/96, c=-11/16, point δ=2/5,y=0
E0=sE((1+d)/2,R_(13,16),Rb,(R_(1,2)-y)*d,R_(17,48),R_(5747,12000),R_(1,6))-(th-R_(11,16))
print("OpenAI geometry, θ=83/96, δ=2/5,y=0: E =",sp.nsimplify(E0.subs({d:R_(2,5),y:0})), float(E0.subs({d:R_(2,5),y:0}))*48000,"/48000")
lx,ly,ell=R_(27,80),R_(41,80),R_(3,20); c=-R_(167,240)
hi=sp.expand(sE((1+d)/2,R_(13,16),1-d,q,lx,ly,ell)-(th+c)); print("high bin E =",hi)
fl=sp.expand(sE(R_(51,100),R_(13,16),1,q,lx,ly,ell)-(th+c)); print("floor bin E =",fl)
im=sp.expand(sE((1+d)/2,dd,R_(76,75)-2*d/3,q,lx,ly,ell)-(th+c)); print("intermediate E =",im)
