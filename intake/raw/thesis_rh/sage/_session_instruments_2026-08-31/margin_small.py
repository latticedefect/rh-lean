from mpmath import mp, mpf, digamma, mpc, log, pi, findroot, quad, cos, cosh, exp
mp.dps = 20

def k(t):
    return (digamma(mpf(1)/4 + mpc(0,1)*t/2)).real - log(pi)
tau0 = findroot(k, mpf(6.3))

def eng(x):
    x = mpf(x)
    if x <= 0: return mpf(0)
    return exp(-1/x)

def smoothTransition(y):
    y = mpf(y)
    a = eng(y); b = eng(1-y)
    if a+b == 0: return mpf(0)
    return a/(a+b)

def bump(w, rIn, rOut):
    d = abs(w)
    if d >= rOut: return mpf(0)
    if d <= rIn: return mpf(1)
    return smoothTransition((rOut - d)/(rOut - rIn))

def margin(L):
    L = mpf(L)
    delta = min(L/4, mpf(3)/20)
    rIn = L/2 - delta
    rOut = L/2
    def gg(w):
        return cosh(w/2)*bump(w, rIn, rOut)
    M0 = quad(lambda w: cosh(w/2)**2*bump(w,rIn,rOut), [-rOut, -rIn, rIn, rOut])
    def ghat(t):
        return quad(lambda w: gg(w)*cos(t*w), [-rOut, -rIn, 0, rIn, rOut])
    I = quad(lambda t: ghat(t)**2*k(t), [mpf('1e-12'), 1, 2, 4, tau0])
    return 2*M0**2 + I/pi, M0, I/pi

for L in ['0.01','0.05','0.1','0.2','0.3','0.4','0.5','0.6','0.69','0.693']:
    m, M0, I = margin(L)
    print("L=%-6s margin=%+.8f   2M0^2=%+.8f  nearband=%+.8f" % (L, float(m), float(2*mpf(M0)**2), float(I)))
