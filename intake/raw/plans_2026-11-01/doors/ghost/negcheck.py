# Sanity check (stdlib only): Aq 2 g for a level-3 bump window g; shows NegExists numerically. Not a proof.
import math, cmath
def digamma(z):
    r = 0
    while z.real < 12:
        r -= 1/z; z += 1
    B = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6]
    s = cmath.log(z) - 1/(2*z)
    for k, b in enumerate(B, 1):
        s -= b/(2*k*z**(2*k))
    return r + s
def kern(t): return digamma(0.25 + 0.5j*t).real - math.log(math.pi)
L = math.log(3)/2
def g(w):
    u = w/L
    return math.exp(-1/(1-u*u)) if abs(u) < 1 else 0.0
def simpson(f, a, b, n=2000):
    h = (b-a)/n; s = f(a)+f(b)
    for i in range(1, n): s += (4 if i%2 else 2)*f(a+i*h)
    return s*h/3
def ghat(t): return 2*simpson(lambda w: g(w)*math.cos(t*w), 0, L, 400)
def A(t): return simpson(lambda w: g(w)*g(w+t), -L-t if False else max(-L, -L-t), min(L, L-t), 800) if t < 2*L else 0.0
T = 120.0; N = 6000
arch = simpson(lambda t: ghat(t)**2*kern(t), 0, T, N)/math.pi
prime = 2*(math.log(2)/math.sqrt(2))*A(math.log(2))
M0 = simpson(lambda w: g(w)*math.cosh(w/2), -L, L, 800)
Aq = arch - prime
print("arch/pi =", arch, " prime =", prime, " Aq =", Aq, " M0 =", M0, " W = Aq+2M0^2 =", Aq+2*M0**2)
print("int ghat^2 dtau/pi =", simpson(lambda t: ghat(t)**2, 0, T, N)/math.pi, " (should be int g^2 =", simpson(lambda w: g(w)**2, -L, L, 800), ")")
