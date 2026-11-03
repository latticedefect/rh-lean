# The 02:21 brief, step 3 and its key output, on the right cone (Tom: "the precise squeeze, dimensions collapse").
# Rung D (lattices Z, Z^2, Z^4, E8, E8+E8). Test datum: h even (log variable), g = h * h~ (Weil cone, ghat = hhat^2),
# photon-free at the rung: hhat(+-iD/4) = 0. Two forms, term by term:
#   P_D (lattice Poisson, folded)  = (1/2pi) Int hhat(t)^2 Lam_D(D/4 + it) dt                     [photon term = 0]
#   W_D (Weil form of Lam_D)       = Sum_rho Phi(rho), Phi(w) = hhat(i(w - D/4))^2               [zero side]
#                                  = A_D + Pr_D                                                   [explicit side, poles = 0]
#     A_D  = (1/2pi) Int 2 hhat(t)^2 (Re psi(D/4 + it) + a0 - log pi) dt                         (archimedean, the rung's Gamma)
#     Pr_D = Sum_x a(x) 2 x^{-D/4} A_h(log x),  Z_D'/Z_D = a0 + Sum a(x) x^{-w}                   (primes, the rung's coefficients)
# Key output: P_D, W_D, A_D, Pr_D per rung, and how they move as D collapses 16 -> 8 -> 4 -> 2 -> 1.
import math, cmath, sys, runpy
sys.path.insert(0, '../../fold_test'); sys.path.insert(0, '..')  # fold_lib from ../../fold_test
import fold_lib as FL
L2 = runpy.run_path('../fold2_lib.py')
Lam, lattices = L2['Lam'], L2['lattices']
name = {1: 'Z^1', 2: 'Z^2', 4: 'Z^4', 8: 'E8', 16: 'E8+E8'}
PI = math.pi

def hh_g(s, om, z):   # hhat of exp(-x^2/(2 s^2)) cos(om x), entire in z
    c = s*math.sqrt(2*PI)/2
    return c*(cmath.exp(-s*s*(z - om)**2/2) + cmath.exp(-s*s*(z + om)**2/2))
def h_g(s, om, x): return math.exp(-x*x/(2*s*s))*math.cos(om*x)

def make(D, s, om, s2=0.35):
    # h = h1 - k h2 with hhat(iD/4) = 0 ; h2 = plain Gaussian width s2
    a = 1j*D/4
    k = (hh_g(s, om, a)/hh_g(s2, 0.0, a)).real
    H = lambda z: hh_g(s, om, z) - k*hh_g(s2, 0.0, z)
    hx = lambda x: h_g(s, om, x) - k*h_g(s2, 0.0, x)
    assert abs(H(a)) < 1e-9*max(1, abs(hh_g(s, om, a)))
    return H, hx

def P_form(D, H):
    Th = lattices[name[D]][1]
    T, n = 40.0, 2000; dt = T/n
    return 2*sum(H((i + .5)*dt).real**2*Lam(D, Th, (i + .5)*dt) for i in range(n))*dt/(2*PI)
def W_zeros(D, H):
    tot = 0.0
    for w, lab in FL.zero_positions(D):
        v = H(1j*(w - D/4))**2
        tot += v.real if abs(w.imag) < 1e-12 else 2*v.real
    return tot
def A_form(D, H):
    a0 = {1: 0.0, 2: 0.0, 4: 0.0, 8: -math.log(2), 16: -math.log(2)}[D]
    T, n = 60.0, 3000; dt = T/n
    return 2*sum(2*H((i + .5)*dt).real**2*(FL.digamma_c(D/4 + 1j*(i + .5)*dt).real + a0 - math.log(PI)) for i in range(n))*dt/(2*PI)
def autocorr(hx, u):
    Y, m = 8.0, 3200; dy = 2*Y/m
    return sum(hx(-Y + (j + .5)*dy)*hx(-Y + (j + .5)*dy + u) for j in range(m))*dy
def Pr_form(D, hx, X=20000):
    a0, co = FL.logder_coeffs(D, X)
    tot = 0.0
    for x, a in co:
        u = math.log(x)
        if u > 7.5: break
        tot += a*2*x**(-D/4)*autocorr(hx, u)
    return tot

out = []
def say(s): print(s, flush=True); out.append(s)
say('rung | window (s, omega) | P_D (lattice) | W_D zeros | A_D (arch) | Pr_D (primes) | A+Pr - W (check) | sign(P), sign(W)')
for D in (16, 8, 4, 2, 1):
    for s, om in ((0.5, 0.0), (0.5, 4.0), (0.5, 8.0), (0.4, 12.0)):
        H, hx = make(D, s, om)
        P = P_form(D, H); W = W_zeros(D, H); A = A_form(D, H); Pr = Pr_form(D, hx)
        say(f'D={D:2d} {name[D]:6s} | ({s},{om:4.1f}) | {P:+.6e} | {W:+.6e} | {A:+.6e} | {Pr:+.6e} | {A + Pr - W:+.1e} | {"+" if P > 0 else "-"} {"+" if W > 0 else "-"}')
open('collapse_out.txt', 'w').write('\n'.join(out) + '\n')
