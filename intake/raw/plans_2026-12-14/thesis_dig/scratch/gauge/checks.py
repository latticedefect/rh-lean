# Quick checks for the gauge-law slice. sage -python checks.py
from mpmath import mp, mpf, besseli, sqrt, log, cosh, findroot, quad, pi, sin, cos, exp, matrix
mp.dps = 30

def r1(b):   # rh-lean ClassGaugeBridge r1: weight exp(2 b cos t) sin^2 t ; = I2(2b)/I1(2b)
    return besseli(2, 2*b)/besseli(1, 2*b)
def chat(b, k):  # decayRatio k b = I_{k+1}(2b)/I_1(2b)
    return besseli(k+1, 2*b)/besseli(1, 2*b)

print("== 1. Wilson at beta*(q) vs Hecke class law, normalised character coefficients")
print("q  beta*    W c1=sech  W c2       H c2=1/(3q)  2D gap/L: Wilson  Hecke=log(3q)")
for q in [2,3,5,7,11,13]:
    eta = log(q)/2; s = 1/cosh(eta)
    bs = findroot(lambda b: r1(b)-s, 2)
    w2 = chat(bs, 2); h2 = mpf(1)/(3*q)
    print(q, mp.nstr(bs,6), mp.nstr(s,6), mp.nstr(w2,6), mp.nstr(h2,6), mp.nstr(-log(w2),6), mp.nstr(log(3*q),6))

print("== 2. pointwise character expansion sum_j r^j chi_{2j}(t) = (1+r)/(1-2r cos 2t + r^2)")
for r in [mpf(1)/2, mpf(1)/7]:
    for t in [mpf('0.3'), mpf('1.1'), mpf('2.5')]:
        lhs = sum(r**j * sin((2*j+1)*t)/sin(t) for j in range(400))
        rhs = (1+r)/(1-2*r*cos(2*t)+r*r)
        print(mp.nstr(r,4), mp.nstr(t,3), mp.nstr(lhs-rhs,3))

print("== 3. q -> 1 limit of the Hecke law: normalised c_{2j} -> 1/(2j+1) (not 1): never weak coupling")
for q in [mpf(2), mpf('1.01'), mpf('1.0001')]:
    r = 1/q
    print(mp.nstr(q,6), [mp.nstr(r**j/(2*j+1),5) for j in range(1,4)])

print("== 4. class-route rate with the Hecke link law: max(4q/(q+1)^2, (1/(3q))^2)")
for q in [2,3,5,7]:
    k = mpf(4*q)/(q+1)**2; a2 = (mpf(1)/(3*q))**2
    print(q, mp.nstr(k,6), mp.nstr(a2,6), 'rate = kappa' if k >= a2 else 'rate = a^2', ' decayRate=-1/2 log max(rate,1/2)=', mp.nstr(-log(max(k, mpf(1)/2))/2,6), ' log cosh eta=', mp.nstr(log(cosh(log(q)/2)),6))
