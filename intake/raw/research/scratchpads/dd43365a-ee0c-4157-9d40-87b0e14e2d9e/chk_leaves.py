from fractions import Fraction as F
def sx(a,d,R_,q): 
    return F(17,48)*(F(1,2)-F(17,50))+a+F(17,50)-1-a*F(5747,12000)-d*F(17,50)+d*R_+d*(a-F(1,2))+F(1,6)*(F(17,50)-F(1,2)+q)
thr={"OAI":F(8999,48000),"photon8500":F(8500,48000),"descA":F(1501,24000),"descB":F(-2999,48000),"half":F(-3,16)}
# high leaf: worst over delta in [0,1] with R=1-delta, q=delta/2, d=13/16, Delta=loss=zeta=0
print("HIGH leaf: max over delta of LHS-RHS (positive => leaf false)")
for name,t in thr.items():
    best=None
    for i in range(0,1001):
        dl=F(i,1000)
        R_=1-dl
        # hslo: 0<=R+dl/2-17/50
        if R_+dl/2-F(17,50)<0 or R_+dl/2-F(17,50)>2: continue
        lhs=sx((1+dl)/2,F(13,16),R_,dl/2)-t
        rhs=F(-331,16000)-F(499,8000)*dl
        v=lhs-rhs
        if best is None or v>best[0]: best=(v,dl)
    print(name,float(best[0]),"at delta",float(best[1]))
print("FLOOR leaf:")
for name,t in thr.items():
    lhs=sx(F(51,100),F(13,16),F(1),F(1,100))-t
    rhs=F(-1137,200000)
    print(name,"LHS=",float(lhs),"RHS=",float(rhs),"false" if lhs>rhs else "holds")
