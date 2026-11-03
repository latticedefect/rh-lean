# Magic window test (Tom 2026-11-02: "read the lean", "and the proof is looking for", "go").
# The Lean (SpherePacking Dim8, ported 2a2ac184) proves its sign as value = sin^2 * Laplace(K), K of fixed sign
# (gRadial_eq_integral_A + A_neg, from Delta(it) > 0). The proof (HodgeRealisation.weil_eq) needs, on photon-free windows,
# weilForm(g) = -B(Ug, Ug). Candidate: N = functions on the imaginary axis, U h(t) = Int h(x) exp(-pi t e^x) e^{a x} dx
# (the fold's Laplace data, t = Im tau), B = -Int K(t) (.)^2 dt with K > 0 (then symm and HodgeHyp are free).
# Fact to check: Q_K(h) = Int K(t) Uh(t)^2 dt = Int Int h(x) h(y) e^{a(x+y)} Ktilde(pi(e^x + e^y)) dx dy, Ktilde = Laplace(K).
# The Weil form is a convolution form Int Int h(x) h(y) w(x - y): translation invariant. Q_K is translation invariant iff
# e^{a(x+y)} Ktilde(pi(e^x+e^y)) depends on x - y only, i.e. Ktilde(z) ~ z^{-2a}, K(t) ~ t^{2a-1}; then
# w(x) ~ (2 cosh(x/2))^{-2a}: for a = 1/4 the throat kernel 1/sqrt(cosh) (BKPlancherel: Fourier = |Gamma(1/4 + i t/2)|^2).
import math, cmath, sys
sys.path.insert(0, '../magic_weil')
from magic_core import phi0, psiI, PI

out = []
def say(s): print(s); out.append(s)

def A(t):   # Lean's A(t) = Re(-t^2 phi0(i/t) - (36/pi^2) psiI(i t))   (MagicFunction.g.CohnElkies.Defs)
    return (-(t*t)*phi0(1j/t) - (36/PI**2)*psiI(1j*t)).real
ts_chk = [0.05, 0.1, 0.3, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0]
say('A(t) (Lean: A_neg, A < 0 for t > 0): ' + ', '.join(f'{t}: {A(t):.4e}' for t in ts_chk))

# quadrature on the axis: t = e^s, s in [-8, 6]
def grid(S0, S1, NS):
    ds = (S1 - S0)/NS
    return [S0 + (i + 0.5)*ds for i in range(NS)], ds
GRID = {'wide': grid(-24.0, 6.0, 2400), 'A': grid(-4.0, math.log(8.0), 900)}
XS = [-3 + 7*k/1400 for k in range(1401)]; dx = XS[1] - XS[0]
def U(h, a, t):
    return sum(h(x)*math.exp(-PI*t*math.exp(x) + a*x) for x in XS)*dx
def Q(K, h, a, g='wide'):
    svals, ds = GRID[g]
    return sum(K(math.exp(s))*U(h, a, math.exp(s))**2*math.exp(s) for s in svals)*ds

a = 0.25
bump = lambda c: (lambda x: math.exp(-((x - c)/0.3)**2))
kernels = {
    'power t^{2a-1} (throat)': lambda t: t**(2*a - 1),
    'e^{-t} t^{-1/2} (generic)': lambda t: math.exp(-t)*t**(-0.5),
    '-A(t) (Viazovska, Lean A_neg)': None,
}
Acache = {}
def negA(t):
    if t not in Acache: Acache[t] = -A(t)
    return Acache[t]
kernels['-A(t) (Viazovska, Lean A_neg)'] = negA
say(f'translation test, a = {a}: Q_K(h_c)/Q_K(h_0) for a bump h_c centred at c (1.000 at every c iff Q_K is a convolution form)')
for name, K in kernels.items():
    if name.startswith('-A'):
        nb = lambda c: (lambda x: math.exp(-((x - c)/0.12)**2))
        q0 = Q(K, nb(1.4), a, 'A')
        rs = [Q(K, nb(c), a, 'A')/q0 for c in (1.6, 1.9, 2.2, 2.6)]
        say(f'  {name:32s} windows at x > log 2 (u > 2, Lean gRadial_eq_integral_A), c = 1.4 -> 1.6, 1.9, 2.2, 2.6: ' + ', '.join(f'{r:.4g}' for r in rs))
    else:
        q0 = Q(K, bump(0.0), a)
        rs = [Q(K, bump(c), a)/q0 for c in (-1.0, -0.5, 0.5, 1.0)]
        say(f'  {name:32s} c=-1,-0.5,+0.5,+1: ' + ', '.join(f'{r:.4f}' for r in rs))
# power kernel: compare with the closed form w(x) = Gamma(2a) pi^{-2a} (2cosh(x/2))^{-2a} ... check the two-point kernel directly
def Qbil(K, h1, h2, a):
    svals, ds = GRID['wide']
    return sum(K(math.exp(s))*U(h1, a, math.exp(s))*U(h2, a, math.exp(s))*math.exp(s) for s in svals)*ds
w = lambda x: math.gamma(2*a)*PI**(-2*a)*(2*math.cosh(x/2))**(-2*a)
for c in (0.0, 0.7, 1.5):
    narrow = lambda c: (lambda x: math.exp(-((x - c)/0.05)**2)/(0.05*math.sqrt(PI)))
    qb = Qbil(kernels['power t^{2a-1} (throat)'], narrow(0.0), narrow(c), a)
    say(f'  power kernel, two narrow bumps at 0 and {c}: Q = {qb:.5f}   closed form w({c}) = {w(c):.5f}')
open('kernel_test_out.txt', 'w').write('\n'.join(out) + '\n')
