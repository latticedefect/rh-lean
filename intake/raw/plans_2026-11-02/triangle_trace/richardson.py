# Richardson extrapolation of kappa_n(r) = K_n(r) - (1/pi) log n (error ~ c(r)/n): 2 kappa_{2n} - kappa_n vs -(1/pi)[Re psi(1/2+ir) + log 2pi].
import math, sys
sys.path.insert(0, '../magic_weil')
from magic_core import digamma_c
def K(n, r):
    return sum(math.cosh((math.pi - 2*math.pi*k/n)*r)/(2*n*math.sin(math.pi*k/n)) for k in range(1, n))/math.cosh(math.pi*r)
out = []
for r in (0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 12.0):
    k1 = K(20000, r) - math.log(20000)/math.pi; k2 = K(40000, r) - math.log(40000)/math.pi
    ext = 2*k2 - k1
    cand = -(digamma_c(0.5 + 1j*r).real + math.log(2*math.pi))/math.pi
    out.append(f'r = {r:5.2f}  extrapolated = {ext:+.10f}  -(1/pi)[Re psi(1/2+ir) + log 2pi] = {cand:+.10f}  diff = {ext - cand:+.1e}')
print('\n'.join(out)); open('richardson_out.txt', 'w').write('\n'.join(out) + '\n')
