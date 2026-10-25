"""
Does periodizing the Satake angle close the Born/Weil gap? 2026-09-21.

u = q^{-s} is periodic in s with period 2 pi i / log q, so one Satake angle
theta corresponds to the whole family tau = (+- theta + 2 pi k)/log q, k in Z,
not to a single spectral parameter. bornWitness uses only k = 0.
This run compares:
  born_0      = 2 sum_i ghat(theta_i)^2                      (as defined)
  born_tau    = 2 sum_i ghat(theta_i / log 2)^2              (k=0, rescaled)
  born_per    = 2 sum_i sum_k ghat((+-theta_i + 2 pi k)/log 2)^2
against weilForm.
"""
import json, math
from mpmath import mp, digamma
RR = RealField(80)

B = BrandtModule(167).hecke_matrix(2)
ev = sorted([float(z) for z in B.change_ring(RDF).eigenvalues()])
TWO_RT2 = 2*math.sqrt(2); L2 = math.log(2)
def satake(lam):
    return math.acos(max(-1.0, min(1.0, lam/TWO_RT2)))
theta = [satake(l) for l in ev]

H = float(0.002)
def bump(a):
    def f(w):
        if abs(w) >= a: return 0.0
        return math.exp(-1/(1-(w/a)**2))
    return f
def ghat(g,a,tau):
    n=int(2*a/H)+1; h=2*a/n; s=0.0
    for i in range(n+1):
        w=-a+i*h; s+=g(w)*math.cos(tau*w)*(h if 0<i<n else h/2)
    return s
def M0(g,a):
    n=int(2*a/H)+1; h=2*a/n; s=0.0
    for i in range(n+1):
        w=-a+i*h; s+=g(w)*math.exp(-w/2)*(h if 0<i<n else h/2)
    return s
def autocorr(g,a,t):
    n=int(4*a/H)+1; h=4*a/n; s=0.0
    for i in range(n+1):
        w=-2*a+i*h; s+=g(w)*g(w+t)*(h if 0<i<n else h/2)
    return s
mp.dps=20
def kfun(tau): return float(digamma(mp.mpf(0.25)+1j*mp.mpf(tau)/2).real)-math.log(math.pi)

KMAX = int(40)
rows=[]
for x in [float(3.0), float(10.0), float(50.0)]:
    a=math.log(x)/2; g=bump(a)
    born0   = 2*sum(ghat(g,a,t)**2 for t in theta)
    borntau = 2*sum(ghat(g,a,t/L2)**2 for t in theta)
    bornper = 0.0
    for t in theta:
        for k in range(-KMAX, KMAX+1):
            for sgn in (1,-1):
                tau = (sgn*t + 2*math.pi*k)/L2
                if tau >= 0:
                    bornper += ghat(g,a,tau)**2
    bornper *= 2
    m0=M0(g,a); TAUMAX=float(400.0); NT=8000; ht=TAUMAX/NT
    arch=0.0
    for j in range(1,NT+1):
        tau=j*ht; gh=ghat(g,a,tau)
        if gh!=0.0: arch+=gh*gh*kfun(tau)*ht
    arch/=math.pi
    prime=0.0; n=2
    while n<=x:
        m=Integer(n)
        if m.is_prime_power():
            Lm=float(RR(m.prime_factors()[0]).log())
            prime+=Lm/math.sqrt(n)*autocorr(g,a,math.log(n))
        n+=1
    W=2*m0*m0+arch-2*prime
    rows.append(dict(x=float(x),born0=float(born0),born_tau=float(borntau),
                     born_per=float(bornper),weil=float(W)))
    print("x %5.1f  weil %.6e" % (x, W))
    print("    born_0   (as defined) %.6e   ratio %.3e" % (born0, born0/W))
    print("    born_tau (k=0 scaled) %.6e   ratio %.3e" % (borntau, borntau/W))
    print("    born_per (periodized) %.6e   ratio %.3e" % (bornper, bornper/W))

json.dump(dict(theta=[float(t) for t in theta], KMAX=KMAX, rows=rows),
          open("sage/_out/377_born_periodized.json","w"), indent=1)
print("WROTE sage/_out/377_born_periodized.json")
