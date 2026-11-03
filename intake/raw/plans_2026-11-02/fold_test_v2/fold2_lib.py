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

