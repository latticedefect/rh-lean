from fractions import Fraction as F
def sx(a,d,R_,q): 
    return F(17,48)*(F(1,2)-F(17,50))+a+F(17,50)-1-a*F(5747,12000)-d*F(17,50)+d*R_+d*(a-F(1,2))+F(1,6)*(F(17,50)-F(1,2)+q)
S_bal=F(14595629,77880000)
S_high=sx(F(1,2),F(13,16),F(1),F(0))
S_floor=sx(F(51,100),F(13,16),F(1),F(1,100))
print("S_bal",S_bal,"S_high(delta=0)",S_high,"S_floor",S_floor)
for name,T in [("A",F(1501,24000)),("B",F(-2999,48000)),("half",F(-3,16))]:
    print(name,"balanced: S-T =",S_bal-T,float(S_bal-T)," need <= -1/40000")
    print(name,"high(delta=0): S-T =",S_high-T,float(S_high-T)," need <= -331/16000 =",float(F(-331,16000)))
    print(name,"floor: S-T =",S_floor-T,float(S_floor-T)," need <= -1137/200000 =",float(F(-1137,200000)))
# gram power exponents
lhs=F(17,48)+F(499,4000)/6
print("gram power LHS exponent (delta=0):",lhs,float(lhs))
for name,e in [("A",F(1501,12000)),("B",F(-2999,24000)),("half",F(-3,8))]:
    print(name,"RHS exp",e,float(e))
