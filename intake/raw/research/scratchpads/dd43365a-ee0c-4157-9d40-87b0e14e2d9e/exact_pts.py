exec(open('mc2.py').read().split("# high leaf worst case")[0])
Ts={'descA':F(1501,24000),'descB':F(-2999,48000),'half':F(-3,16),'openai':F(8999,48000)}
# high point
for k,T in Ts.items():
    lhs=srcexp(F(1,2),F(13,16),F(1),F(0))-T
    rhs=F(-331,16000)
    print('high pt delta=0,q=0,R=1,d=13/16,zeta=0,loss=0,Delta=0:',k,'lhs-rhs=',lhs-rhs)
# balanced point
delta=F(23,60); x=F(1,2)
R=brc(delta,F(0))
print('BRC(23/60,0)=',R, float(R),'hslo',float(R+delta/2-F(17,50)))
for k,T in Ts.items():
    lhs=srcexp((1+delta)/2,F(13,16),R,delta*x)-T
    rhs=F(-1,40000)
    print('balanced pt delta=23/60,x=1/2,Delta=0,loss=0,zeta=0,d=13/16:',k,'lhs-rhs=',lhs-rhs,float(lhs-rhs))
