"""
Numerical test of the Polya gap written as one double integral.
2026-09-21.

Var_mu(f)  = 1/2 int int (f(w)-f(w'))^2 rho(w) rho(w') dw dw',  rho = 4 cosh(w/2) Phi(w)
E(f)       = 1/2 int int (f(w)-f(w'))^2 Phi(w) Phi(w') dnu(|w-w'|)
             nu = kappa(u) du + sum_{n<=x} (Lambda(n)/sqrt(n)) delta_{log n}
             kappa(u) = exp(-u/2)/(1-exp(-2u))
Gap claim: (1/8) Var <= E.
Also reports the bracket  nu-density - 2 cosh(w/2) cosh(w'/2).
"""
import json, math

RR = RealField(80)
PI = RR(pi)

NTERM = 60

def Phi(u):
    # Phi is EVEN; the series converges fast only for u >= 0 (for u < 0 it
    # needs ~exp(-u) terms), so fold first.
    u = abs(RR(u)); s = RR(0)
    e2 = (2*u).exp(); e9 = (9*u/2).exp(); e5 = (5*u/2).exp()
    for n in range(1, NTERM+1):
        n2 = RR(n)**2; n4 = RR(n)**4
        s += (2*PI**2*n4*e9 - 3*PI*n2*e5) * (-(PI*n2*e2)).exp()
    return s

def rho(u):
    return 4*RR(u/2).cosh()*Phi(u)

def kappa(u):
    u = RR(u)
    return (-u/2).exp()/(1 - (-2*u).exp())

# --- check 1: total mass of rho
def simpson(g, a, b, N):
    a = RR(a); b = RR(b); h = (b-a)/N; s = g(a)+g(b)
    for i in range(1, N):
        s += (4 if i % 2 else 2)*g(a+i*h)
    return s*h/3

MASS_R = RR(12)
mass = simpson(rho, -MASS_R, MASS_R, 800)
print("check_rho_total_mass", mass.str(digits=12))

# --- windows: even bump supported in [-a,a]
def bump(a):
    a = RR(a)
    def f(w):
        w = RR(w)
        if abs(w) >= a: return RR(0)
        return (-1/(1-(w/a)**2)).exp()
    return f

def jump(f, u, R, N):
    # J(u) = int Phi(w) Phi(w+u) (f(w)-f(w+u))^2 dw
    g = lambda w: Phi(w)*Phi(w+u)*(f(w)-f(w+u))**2
    return simpson(g, -R, R, N)

def variance(f, R, N):
    m0 = simpson(lambda w: rho(w), -R, R, N)
    m1 = simpson(lambda w: f(w)*rho(w), -R, R, N)
    m2 = simpson(lambda w: f(w)**2*rho(w), -R, R, N)
    return m2/m0 - (m1/m0)**2, m0

def energy(f, x, R, N, UMAX, NU):
    # archimedean
    def integrand(u):
        if u <= RR(1e-9): return RR(0)
        return kappa(u)*jump(f, u, R, N)
    h = RR(UMAX)/NU; tot = RR(0)
    for i in range(1, NU+1):
        u = i*h
        tot += integrand(u)*h
    # prime atoms
    prim = RR(0)
    for n in range(2, int(x)+1):
        L = RR(0)
        m = Integer(n)
        if m.is_prime_power():
            L = RR(m.prime_factors()[0]).log()
        if L > 0:
            prim += (L/RR(n).sqrt())*jump(f, RR(n).log(), R, N)
    return tot, prim

rows = []
for x in [RR(1.2), RR(2.0), RR(5.0), RR(20.0)]:
    a = x.log()/2
    f = bump(a)
    R = RR(10)
    var, m0 = variance(f, R, 400)
    arch, prim = energy(f, x, R, 300, RR(8), 240)
    E = arch + prim
    lhs = var/8
    rows.append(dict(x=float(x), a=float(a),
                     var=float(var), arch=float(arch), prim=float(prim),
                     E=float(E), lhs=float(lhs),
                     gap_holds=bool(lhs <= E),
                     ratio=float(E/var) if var != 0 else None))
    print("x", float(x), "a", float(a), "Var", float(var),
          "E_arch", float(arch), "E_prime", float(prim),
          "E/Var", float(E/var) if var != 0 else None,
          "holds", bool(lhs <= E))

# --- bracket sign map
brk = []
for (w, wp) in [(0.1,0.0),(0.5,0.0),(1.0,0.0),(2.0,0.0),(3.0,0.0),
                (1.0,1.0),(2.0,2.0),(3.0,3.0),(2.0,-2.0),(3.0,-3.0)]:
    d = abs(RR(w)-RR(wp))
    k = kappa(d) if d > RR(1e-9) else None
    c = 2*RR(w/2).cosh()*RR(wp/2).cosh()
    brk.append(dict(w=float(w), wp=float(wp), delta=float(d),
                    kappa=float(k) if k is not None else None,
                    cosh_demand=float(c),
                    bracket=float(k-c) if k is not None else None))
    print("bracket w", w, "w'", wp, "kappa", float(k) if k is not None else None,
          "demand", float(c), "sign", "POS" if (k is not None and k>c) else "NEG")

json.dump(dict(mass=float(mass), rows=rows, bracket=brk),
          open("sage/_out/369_polya_gap_double_integral_test.json","w"), indent=1)
print("WROTE sage/_out/369_polya_gap_double_integral_test.json")
