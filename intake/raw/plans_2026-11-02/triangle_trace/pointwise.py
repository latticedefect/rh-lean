# Pointwise kernel of the order-n elliptic term: K_n(r) = sum_{k=1}^{n-1} cosh((pi - 2 pi k/n) r) / (2 n sin(pi k/n) cosh(pi r)).
# Compare kappa(r) = lim [K_n(r) - (1/pi) log n] with the local cusp kernel -(1/pi) Re psi(1 + i r) + c, and look for any
# residual oscillation (a zeta'/zeta(1+2ir) part would oscillate with the primes).
import math, sys
sys.path.insert(0, '../magic_weil')
from magic_core import digamma_c, zeta_em
def K(n, r):
    return sum(math.cosh((math.pi - 2*math.pi*k/n)*r)/(2*n*math.sin(math.pi*k/n)) for k in range(1, n))/math.cosh(math.pi*r)
out = []
def say(s): print(s); out.append(s)
rs = [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0]
kap = {}
for r in rs:
    a, b = K(20000, r) - math.log(20000)/math.pi, K(40000, r) - math.log(40000)/math.pi
    kap[r] = b
    ps = digamma_c(1 + 1j*r).real
    say(f'r = {r:4.2f}  kappa(n=2e4) = {a:+.8f}  kappa(n=4e4) = {b:+.8f}  kappa + Re psi(1+ir)/pi = {b + ps/math.pi:+.8f}')
c = [kap[r] + digamma_c(1 + 1j*r).real/math.pi for r in rs]
say(f'spread of kappa + Re psi(1+ir)/pi over r in [0, 8]: {max(c) - min(c):.2e}  (constant = {sum(c)/len(c):+.8f}; (1/pi)(log(2/pi)?) {math.log(2/math.pi)/math.pi:+.8f}, -(log 2)/pi {-math.log(2)/math.pi:+.8f}, -gamma/pi {-0.5772156649/math.pi:+.8f})')
open('pointwise_out.txt', 'w').write('\n'.join(out) + '\n')

say('candidate kappa(r) = -(1/pi)[Re psi(1/2 + i r) + log(2 pi)]:')
worst = 0.0
for r in rs:
    cand = -(digamma_c(0.5 + 1j*r).real + math.log(2*math.pi))/math.pi
    worst = max(worst, abs(kap[r] - cand))
    say(f'  r = {r:4.2f}  kappa = {kap[r]:+.8f}  candidate = {cand:+.8f}  diff = {kap[r] - cand:+.2e}')
say(f'  max |diff| = {worst:.2e} (n = 4e4; finite-n error ~ r^2/n)')
open('pointwise_out.txt', 'w').write('\n'.join(out) + '\n')
