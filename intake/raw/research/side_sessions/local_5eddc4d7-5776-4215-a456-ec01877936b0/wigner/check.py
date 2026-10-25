# Direct test of the meeting point on the constructed photon levels θ_S = 36 θ_b(t/√j) θ_b(t√j).
#  (★)  M_j(s) = 36·C_j(s) + 6[Λ(s)(j^{s/2}+j^{-s/2}) + Λ(s-1)(j^{1-s/2}+j^{s/2-1})],  0<Re s<2
#  (★★) ∫_0^∞ C_j(1+2ix) j^{y-1} dj = Λ(½-y+ix) Λ(½+y+ix) = |Λ(½+y+ix)|²,  |y|<½
# with ψ = θ_b - b0 - b0/t,  C_j(s) = ∫_0^∞ ψ(t/√j) ψ(t√j) t^{s-1} dt.
import mpmath as mp
mp.mp.dps = 30
b0 = mp.mpf(1)/6
NMAX = 4000
r = [0]*(NMAX+1)
import math
R = int(math.isqrt(4*NMAX))+2
for x in range(-R, R+1):
    for y in range(-R, R+1):
        n = x*x - x*y + y*y
        if n <= NMAX: r[n] += 1
b = [mp.mpf(v)/6 for v in r]
c = 2*mp.pi/mp.sqrt(3)
def theta_raw(t):
    s = mp.mpf(0)
    for n in range(NMAX+1):
        if b[n] == 0: continue
        e = mp.exp(-c*n*t)
        s += b[n]*e
        if n > 5 and e < mp.mpf(10)**(-40): break
    return s
def theta(t):
    t = mp.mpf(t)
    return theta_raw(t) if t >= 1 else theta_raw(1/t)/t
def psi(t): return theta(t) - b0 - b0/t
def Lam(w):
    w = mp.mpc(w)
    return (mp.sqrt(3)/(2*mp.pi))**w * mp.gamma(w) * mp.zeta(w) * mp.dirichlet(w, [0,1,-1])
def Lam_int(w):  # PhotonTarget.completed, from the Lean definition
    f = lambda t: (theta(t)-b0)*(t**(w-1) + t**(-w))
    return mp.quad(f, [1, 2, 4, 8, 40]) + b0/(w-1) - b0/w
def M(j, s):     # PhotonLevel.M for the constructed level (S0 = 1)
    f = lambda t: (36*theta(t/mp.sqrt(j))*theta(t*mp.sqrt(j)) - 1)*(t**(s-1) + t**(1-s))
    T = 40*mp.sqrt(j)
    return mp.quad(f, [1, 2, 4, 8, 16, 32, T]) + 1/(s-2) - 1/s
def C(j, s):     # connected part; Ψ_j(1/t) = t² Ψ_j(t) folds (0,1) onto (1,∞)
    f = lambda t: psi(t/mp.sqrt(j))*psi(t*mp.sqrt(j))*(t**(s-1) + t**(1-s))
    return mp.quad(f, [1, 2, 4, 8, 16, 64, mp.inf])
print("Λ check (Lean completed vs ζ·L(χ₋₃) completed):")
for w in [mp.mpc(0.3, 2), mp.mpc(0.5, 14.1)]:
    print("  w =", w, mp.nstr(Lam_int(w), 15), mp.nstr(Lam(w), 15))
print("(★) on the constructed levels:")
for j in [1, 2, 5]:
    for s in [mp.mpc(1, 3), mp.mpc(0.7, 1.3)]:
        lhs = M(j, s)
        rhs = 36*C(j, s) + 6*(Lam(s)*(j**(s/2) + j**(-s/2)) + Lam(s-1)*(j**(1-s/2) + j**(s/2-1)))
        print("  j=%d s=%s  M=%s  rhs=%s  |diff|=%s" % (j, mp.nstr(s,4), mp.nstr(lhs,14), mp.nstr(rhs,14), mp.nstr(abs(lhs-rhs),3)))
