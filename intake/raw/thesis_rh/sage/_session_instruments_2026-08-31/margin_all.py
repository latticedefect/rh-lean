from mpmath import mp, mpf, digamma, mpc, log, pi, findroot, quad, cos, cosh, exp, floor, sqrt
mp.dps = 15

def k(t):
    return (digamma(mpf(1)/4 + mpc(0,1)*t/2)).real - log(pi)
tau0 = findroot(k, mpf(6.3))

def eng(x):
    x = mpf(x)
    if x <= 0: return mpf(0)
    return exp(-1/x)
def smoothTransition(y):
    y = mpf(y)
    if y <= 0: return mpf(0)
    if y >= 1: return mpf(1)
    a = eng(y); b = eng(1-y)
    return a/(a+b)
def mk_bump(rIn, rOut):
    def bump(w):
        d = abs(w)
        if d >= rOut: return mpf(0)
        if d <= rIn: return mpf(1)
        return smoothTransition((rOut - d)/(rOut - rIn))
    return bump

def vonMangoldt(n):
    m = n; p = 2; fac = {}
    while p*p <= m:
        while m % p == 0:
            fac[p] = fac.get(p,0)+1; m//=p
        p += 1
    if m > 1: fac[m] = fac.get(m,0)+1
    if len(fac) == 1:
        return log(mpf(list(fac.keys())[0]))
    return mpf(0)

def margin(L):
    L = mpf(L)
    delta = min(L/4, mpf(3)/20)
    rIn = L/2 - delta; rOut = L/2
    b = mk_bump(rIn, rOut)
    g = lambda w: cosh(w/2)*b(w)
    M0 = quad(lambda w: cosh(w/2)**2*b(w), [-rOut,-rIn,rIn,rOut])
    ghat = lambda t: quad(lambda w: g(w)*cos(t*w), [-rOut,-rIn,0,rIn,rOut])
    I = quad(lambda t: ghat(t)**2*k(t), [mpf('1e-12'),1,2,4,tau0])/pi
    x = exp(L); N = int(floor(x))
    comb = mpf(0)
    for n in range(1, N+1):
        Lam = vonMangoldt(n)
        if Lam == 0: continue
        t = log(mpf(n))
        A = quad(lambda w: g(w)*g(w+t), [-rOut, -rIn, rIn-t, -t, rOut-t])
        comb += Lam/sqrt(mpf(n))*A
    return 2*M0**2 + I - 2*comb, 2*M0**2, I, comb

for L in ['0.7','0.8','1.0','1.2','1.5','2.0','2.5','3.0','3.5','4.0','5.0','6.0']:
    m, p, I, c = margin(L)
    print("L=%-5s margin=%+.6f  2M0^2=%+.6f  near=%+.6f  comb=%.6f" % (L, float(m), float(p), float(I), float(c)))
