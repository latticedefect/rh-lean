# fold_test_v2: the folded lattice form on the Weil cone, photon removed (stdlib only).
# Lattice L_D (self-dual), Theta(s) = sum_v exp(-pi s |v|^2), Theta(1/s) = s^{D/2} Theta(s).
# Fold: P_D[g] = int theta_D(x) g(x) dx, theta_D(x) = Theta(e^x) e^{xD/4} (even in x).
# Exact split: theta_D = e^{xD/4} + e^{-xD/4} + R_D,  R_D^(t) = Lam_D(D/4 + i t)  (real), so
#   P_D[g] = ghat(iD/4) + ghat(-iD/4)   [photon]   +  (1/2pi) int ghat(t) Lam_D(D/4+it) dt.
# Weil cone g = h * h~ (ghat = |hhat|^2 >= 0 on R); photon-free: hhat(+-iD/4) = 0.
# => on the photon-free Weil cone, P_D is the multiplier Lam_D(D/4+it): its sign decides everything.
import math, sys

def sigma(k, n):
    return sum(d**k for d in range(1, n+1) if n % d == 0)

N = 60
# tau(n) from q prod (1-q^n)^24
c = [0]*(N+1); c[0] = 1
for n in range(1, N+1):
    for _ in range(24):
        for j in range(N, n-1, -1):
            c[j] -= c[j-n]
tau = [0] + [c[n-1] for n in range(1, N+1)]
assert tau[1:6] == [1, -24, 252, -1472, 4830]

def theta3(s):
    return 1 + 2*sum(math.exp(-math.pi*s*n*n) for n in range(1, 40))

def even_theta(coef):           # |v|^2 = 2n
    return lambda s: 1 + sum(coef[n]*math.exp(-2*math.pi*s*n) for n in range(1, N+1))

E8c = [0] + [240*sigma(3, n) for n in range(1, N+1)]
E16c = [0] + [480*sigma(7, n) for n in range(1, N+1)]
Lc = [0] + [65520*(sigma(11, n) - tau[n])//691 for n in range(1, N+1)]
assert Lc[1] == 0 and Lc[2] == 196560
lattices = {
    'Z^1': (1, theta3), 'Z^2': (2, lambda s: theta3(s)**2), 'Z^4': (4, lambda s: theta3(s)**4),
    'Z^8': (8, lambda s: theta3(s)**8), 'E8': (8, even_theta(E8c)),
    'E8+E8': (16, even_theta(E16c)), 'Leech': (24, even_theta(Lc)),
}
for name, (D, Th) in lattices.items():          # modularity check at s = 1.7
    s = 1.7; assert abs(Th(1/s) - s**(D/2)*Th(s)) < 1e-9*Th(1/s), name

M, X = 6000, 4.5
xs = [X*i/M for i in range(M+1)]
_cache = {}
W = [(1 if i in (0, M) else (4 if i % 2 else 2)) for i in range(M+1)]
def Lam(D, Th, t):
    # Lam_D(D/4+it) = 2 int_0^inf (Theta(e^x)-1) e^{xD/4} cos(tx) dx - (D/2)/(D^2/16+t^2)
    key = (D, id(Th))
    if key not in _cache:
        _cache[key] = [W[i]*(Th(math.exp(x)) - 1)*math.exp(x*D/4) for i, x in enumerate(xs)]
    base = _cache[key]
    h = X/M
    S = sum(b*math.cos(t*x) for b, x in zip(base, xs))
    return 2*S*h/3 - (D/2)/(D*D/16 + t*t)
def _unused(D, Th, t):
    f = []
    h = X/M
    S = f[0] + f[-1] + 4*sum(f[1:-1:2]) + 2*sum(f[2:-1:2])
    return 2*S*h/3 - (D/2)/(D*D/16 + t*t)

out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); out.append(s)

say('closed-form checks: E8 Lam(2) = -5/6 =', -5/6, ' E8+E8 Lam(4) = 1/60 =', 1/60)
ts = [0.05*k for k in range(0, 321)]   # t in [0, 16]
for name, (D, Th) in lattices.items():
    vals = [Lam(D, Th, t) for t in ts]
    ch = [round((ts[k-1]+ts[k])/2, 2) for k in range(1, len(ts)) if vals[k-1]*vals[k] < 0]
    g = abs(math.gamma(D/4))
    say(f'{name:6s} D={D:2d}  Lam(D/4) = {vals[0]:+.6g}   sign changes t<16: {ch if ch else "none"}'
        f'   min/max Lam*e^(pi t/2): {min(v*math.exp(math.pi*t/2) for v,t in zip(vals,ts)):+.3g} / {max(v*math.exp(math.pi*t/2) for v,t in zip(vals,ts)):+.3g}')

# Parseval check of the split on a photon-free Weil-cone datum (E8 and Z^1):
# h = Gaussian combination, even, with hhat(iD/4) = 0; g = h*h, ghat = hhat^2.
def check(name):
    D, Th = lattices[name]; a = D/4
    # h(x) = e^{-x^2/2} - k e^{-x^2/(2 s^2)}/s ; hhat(t)= sqrt(2pi)[e^{-t^2/2} - k e^{-s^2 t^2/2}]
    s = 0.6; k = math.exp(a*a/2)/math.exp(s*s*a*a/2)          # kills hhat(+-ia)
    hh = lambda t: math.sqrt(2*math.pi)*(math.exp(-t*t/2) - k*math.exp(-s*s*t*t/2))
    hi = lambda z2: math.sqrt(2*math.pi)*(math.exp(z2/2) - k*math.exp(s*s*z2/2))  # hhat(i y), z2=y^2
    assert abs(hi(a*a)) < 1e-12
    # g = h * h~ (h even): g(x) = sqrt(pi)[e^{-x^2/4} - 2k e^{-x^2/(2(1+s^2))} sqrt(2/(1+s^2)) /sqrt(2)... ] compute numerically
    hx = lambda x: math.exp(-x*x/2) - k*math.exp(-x*x/(2*s*s))/s
    def g(x):
        # closed form Gaussian convolutions: int e^{-(x-y)^2/2A}e^{-y^2/2B}dy = sqrt(2pi AB/(A+B)) e^{-x^2/2(A+B)}
        def cv(A, B, cA, cB): return cA*cB*math.sqrt(2*math.pi*A*B/(A+B))*math.exp(-x*x/(2*(A+B)))
        return cv(1,1,1,1) - 2*cv(1,s*s,1,k/s) + cv(s*s,s*s,k/s,k/s)
    # position side: int theta_D(x) g(x) dx over R
    L = 30.0; m = 6000; hstep = 2*L/m
    th = lambda x: Th(math.exp(abs(x)))*math.exp(abs(x)*D/4)
    pos = sum((1 if 0<i<m else 0.5)*th(-L+i*hstep)*g(-L+i*hstep) for i in range(m+1))*hstep
    # spectral side
    T = 20.0; mt = 800; dt = T/mt
    spec = 2*sum((1 if 0<i<mt else 0.5)*hh(i*dt)**2*Lam(D, Th, i*dt) for i in range(mt+1))*dt/(2*math.pi)
    photon = 2*hi(a*a)**2
    say(f'Parseval {name}: position {pos:.10g}  photon+spectral {photon+spec:.10g}  (photon {photon:.2g})')
for nm in ('E8', 'Z^1', 'E8+E8'):
    check(nm)

# continuous ladder Z^D = theta3^D, D in (0, 10]: first sign change of Lam on its unitary line
say('continuous ladder theta3^D: D, Lam(D/4), first sign change in t<16')
for D10 in range(5, 101, 5):
    _cache.clear()
    D = D10/10; Th = (lambda D: (lambda s: theta3(s)**D))(D)
    vals = [Lam(D, Th, t) for t in ts]
    ch = next((round(ts[k], 2) for k in range(1, len(ts)) if vals[k-1]*vals[k] < 0), None)
    say(f'  D={D:4.1f}  Lam={vals[0]:+.5g}  first change: {ch}')
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
