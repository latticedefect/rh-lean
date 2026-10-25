from fractions import Fraction as F
def den(y): return (F(37)+34*y)/18
def pw(y): return (7+18*y+8*y*y)/F(9)
def bd(d,y): return (F(5,6)-d)*den(y)+d*pw(y)
def cut(d,y): return 1+d*pw(y)/(2*bd(d,y))
def R(d,y): return 1-F(5,6)+(F(5,6)-d)*cut(d,y)
def sx(a,d,R_,q): 
    return F(17,48)*(F(1,2)-F(17,50))+a+F(17,50)-1-a*F(5747,12000)-d*F(17,50)+d*R_+d*(a-F(1,2))+F(1,6)*(F(17,50)-F(1,2)+q)
d=F(2,5); x=F(1,2); y=F(1,2)-x
R0=R(d,y); a=(1+d)/2; dd=F(13,16); q=d*x
S=sx(a,dd,R0,q)
print("R=",R0,float(R0),"hslo",float(R0+d/2-F(17,50)))
print("sourceExponent=",S,float(S))
print("minus 17/96 =",S-F(17,96), "expected 804379/77880000 =",F(804379,77880000))
for name,theta in [("OAI",F(41999,48000)),("photon",F(41500,48000)),("descA",F(36002,48000)),("descB",F(30001,48000)),("half",F(1,2))]:
    thr=theta-F(33000,48000)
    lhs=S-thr
    print(name,"theta+c=",float(thr),"LHS=",float(lhs),"RHS(-1/40000)=",-1/40000, "leaf holds?",lhs<=F(-1,40000))
