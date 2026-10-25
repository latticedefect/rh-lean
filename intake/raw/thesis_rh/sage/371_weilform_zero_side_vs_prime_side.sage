"""
The Weil form of the Polya window, computed two ways. 2026-09-21.

Tree definition (RiemannHypothesis/WeilForm.lean):
  W_x(g) = 2 M0(g)^2 + (1/pi) int_0^inf ghat(tau)^2 k(tau) dtau
             - 2 sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n)
  M0(g)=int g e^{-w/2}, ghat(tau)=int g cos(tau w), k(tau)=Re psi(1/4+i tau/2)-log pi,
  A_g(t)=int g(w) g(w+t).
Zero side of the same quadratic form: 2 * sum_{gamma>0} ghat(gamma)^2,
a sum of SQUARES (no cancellation) when the zeros are on the line.
g = Phi * f with f an even compact bump at level x.
"""
import json, time, math

RR = RealField(80); PI = RR(pi)
H = float(0.002); WR = float(3.0)
NW = int(round(2*WR/H))

def Phi_exact(u):
    u = abs(RR(u)); s = RR(0)
    e2=(2*u).exp(); e9=(9*u/2).exp(); e5=(5*u/2).exp()
    for n in range(1,61):
        n2=RR(n)**2; n4=RR(n)**4
        s += (2*PI**2*n4*e9 - 3*PI*n2*e5)*(-(PI*n2*e2)).exp()
    return s

TMIN=-WR-float(3.0); TMAX=WR+float(3.0); NT=int(round((TMAX-TMIN)/H))
print("ETA: %d Phi evals (~5s), then per level: ghat on tau-grid + zeros (~20s)"%(NT+1))
t0=time.time(); PHI=[float(Phi_exact(TMIN+i*H)) for i in range(NT+1)]
print("table %.1fs"%(time.time()-t0))
def phi_at(t):
    i=int(round((t-TMIN)/H))
    return PHI[i] if 0<=i<=NT else 0.0

def bump(a):
    def f(w):
        if abs(w)>=a: return 0.0
        return math.exp(-1/(1-(w/a)**2))
    return f

def gfun(f):
    return lambda w: phi_at(w)*f(w)

def M0(g):
    s=0.0
    for i in range(NW+1):
        w=-WR+i*H; s+=g(w)*math.exp(-w/2)*H
    return s

def ghat(g,tau):
    s=0.0
    for i in range(NW+1):
        w=-WR+i*H
        gv=g(w)
        if gv==0.0: continue
        s+=gv*math.cos(tau*w)*H
    return s

def autocorr(g,t):
    s=0.0
    for i in range(NW+1):
        w=-WR+i*H
        gv=g(w)
        if gv==0.0: continue
        s+=gv*g(w+t)*H
    return s

def kfun(tau):
    return float(psi(ComplexField(80)(0.25, tau/2)).real()) - math.log(math.pi)

from mpmath import zetazero
NZ=60
t0=time.time()
ZER=[float(zetazero(k).imag) for k in range(1,NZ+1)]
print("zeros: %d in %.1fs, first %.6f last %.6f"%(len(ZER),time.time()-t0,ZER[0],ZER[-1]))

rows=[]
for x in [float(2.0), float(5.0), float(20.0)]:
    t1=time.time()
    a=math.log(x)/2; g=gfun(bump(a))
    m0=M0(g)
    # archimedean integral
    TAUMAX=float(200.0); NTAU=4000; ht=TAUMAX/NTAU
    arch=0.0
    for j in range(1,NTAU+1):
        tau=j*ht
        gh=ghat(g,tau)
        if gh==0.0: continue
        arch+=gh*gh*kfun(tau)*ht
    arch/=math.pi
    prime=0.0
    n=2
    while n<=x:
        m=Integer(n)
        if m.is_prime_power():
            L=float(RR(m.prime_factors()[0]).log())
            prime+=L/math.sqrt(n)*autocorr(g,math.log(n))
        n+=1
    W = 2*m0*m0 + arch - 2*prime
    zside = 2*sum(ghat(g,gam)**2 for gam in ZER)
    rows.append(dict(x=float(x),M0=float(m0),arch=float(arch),prime=float(prime),
                     W=float(W),zero_side=float(zside),
                     ratio=float(zside/W) if W!=0 else None,
                     secs=float(round(time.time()-t1,1))))
    print("x",x,"2M0^2 %.6e"%(2*m0*m0),"arch %.6e"%arch,"-2*prime %.6e"%(-2*prime))
    print("     W_x(g) = %.6e"%W," zero-side 2*sum ghat(gamma)^2 = %.6e"%zside,
          " ratio %.4f"%(zside/W if W else float('nan')),"(%.1fs)"%(time.time()-t1))

json.dump(dict(H=float(H),n_zeros=len(ZER),rows=rows),
          open("sage/_out/371_weilform_zero_side_vs_prime_side.json","w"),indent=1)
print("WROTE sage/_out/371_weilform_zero_side_vs_prime_side.json")
