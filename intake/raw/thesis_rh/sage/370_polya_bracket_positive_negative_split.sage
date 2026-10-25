"""
Where the Polya gap surplus comes from: positive vs negative part of the
bracket integrand. 2026-09-21.

E - (1/8) Var = (1/2) int int (f(w)-f(w'))^2 Phi(w) Phi(w')
                        [ dnu(|w-w'|) - 2 cosh(w/2) cosh(w'/2) ]
Phi is tabulated once on a shared grid (w and u share spacing, so w+u is a
grid point) and every inner evaluation is a lookup.
"""
import json, time, math

RR = RealField(80); PI = RR(pi)

H    = float(0.005)
WMIN, WMAX = float(-3.0), float(3.0)
UMAX = float(2.5)
NW = int(round((WMAX-WMIN)/H))
NU = int(round(UMAX/H))

def Phi_exact(u):
    u = abs(RR(u)); s = RR(0)
    e2=(2*u).exp(); e9=(9*u/2).exp(); e5=(5*u/2).exp()
    for n in range(1,61):
        n2=RR(n)**2; n4=RR(n)**4
        s += (2*PI**2*n4*e9 - 3*PI*n2*e5)*(-(PI*n2*e2)).exp()
    return s

TMIN = WMIN - float(0.5)
TMAX = WMAX + UMAX + float(0.5)
NT = int(round((TMAX-TMIN)/H))
print("ETA: table %d Phi evals (~10s), then 4 levels x %d x %d grid (~40s each)"
      % (NT+1, NW+1, NU))
t0=time.time()
PHI=[0.0]*(NT+1)
for i in range(NT+1):
    PHI[i]=float(Phi_exact(TMIN+i*H))
print("table built in %.1fs" % (time.time()-t0))

def phi_at(t):
    i=int(round((t-TMIN)/H))
    if i<0 or i>NT: return 0.0
    return PHI[i]

def kappa(u): return math.exp(-u/2)/(1-math.exp(-2*u))

def bump(a):
    def f(w):
        if abs(w)>=a: return 0.0
        return math.exp(-1/(1-(w/a)**2))
    return f

def variance(f):
    m0=m1=m2=0.0
    for i in range(NW+1):
        w=WMIN+i*H; r=4*math.cosh(w/2)*phi_at(w)
        m0+=r*H; m1+=f(w)*r*H; m2+=f(w)**2*r*H
    return m2/m0-(m1/m0)**2

def jump(f,u):
    s=0.0
    for i in range(NW+1):
        w=WMIN+i*H; wp=w+u
        pw=phi_at(w)
        if pw==0.0: continue
        s+=pw*phi_at(wp)*(f(w)-f(wp))**2*H
    return s

def bracket_split(f):
    pos=neg=0.0
    for j in range(1,NU+1):
        u=j*H; k=kappa(u)
        for i in range(NW+1):
            w=WMIN+i*H; wp=w+u
            pw=phi_at(w)
            if pw==0.0: continue
            wt=pw*phi_at(wp)*(f(w)-f(wp))**2
            if wt==0.0: continue
            br=k-2*math.cosh(w/2)*math.cosh(wp/2)
            v=wt*br*H*H
            if br>=0: pos+=v
            else: neg+=v
    return pos,neg

out=open("sage/_out/370_rows.jsonl","w")
rows=[]
for x in [float(2.0),float(5.0),float(20.0),float(100.0)]:
    t1=time.time()
    a=math.log(x)/2; f=bump(a)
    var=variance(f)
    pos,neg=bracket_split(f)
    atoms=0.0
    n=2
    while math.log(n)<=UMAX and n<=x:
        m=Integer(n)
        if m.is_prime_power():
            L=float(RR(m.prime_factors()[0]).log())
            atoms+=(L/math.sqrt(n))*jump(f,math.log(n))
        n+=1
    surplus=pos+neg+atoms
    row=dict(x=float(x),var=float(var),pos=float(pos),neg=float(neg),atoms=float(atoms),surplus=float(surplus),
             neg_over_pos=(float(abs(neg)/pos) if pos else None),
             surplus_nonneg=bool(surplus>=0),secs=float(round(time.time()-t1,1)))
    rows.append(row); out.write(json.dumps(row)+"\n"); out.flush()
    print("x",x,"Var %.6e"%var,"POS %.6e"%pos,"NEG %.6e"%neg,
          "|neg|/pos %.3e"%(abs(neg)/pos if pos else float('nan')),
          "atoms %.6e"%atoms,"surplus %.6e"%surplus,"nonneg",bool(surplus>=0),
          "(%.1fs)"%(time.time()-t1))
out.close()
json.dump(dict(H=float(H),UMAX=float(UMAX),rows=rows),
          open("sage/_out/370_polya_bracket_positive_negative_split.json","w"),indent=1)
print("WROTE sage/_out/370_polya_bracket_positive_negative_split.json")
