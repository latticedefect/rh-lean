"""lowbox.py -- zeros with |Im| < t1 (incl. real axis): argument principle on [1-sg, sg] x [-t1, t1] (Z - P, P = poles of Lambda = 2 for pole-bearing, 0 for DH),
   plus sign changes of s(s-1)Lambda(s) on the real axis sigma in [1/2, sg]. Updates real_axis_zeros in zeros_<NAME>.json."""
import sys, json, math
import mpmath as mp
import zeros as Zr
from zeros import *   # NOTE: zeros.py parses sys.argv (NAME H NPROC)
name = Zr.NAME
P = 0 if name == 'DH' else 2
n = count_box(1 - SG, SG, -T1, T1)
print('%s: arg principle on [%.2f,%.2f] x [-%.1f,%.1f]: Z - P = %.3f => Z = %.3f (P = %d)' % (name, 1 - SG, SG, T1, T1, n, n + P, P))
G = (lambda s: s * (s - 1) * LAM(s)) if P else LAM
xs = [0.5003 + k * 0.001 for k in range(0, int((SG - 0.5) / 0.001))]
vals = [mp.re(G(mp.mpf(x))) for x in xs]
real = []
for k in range(len(xs) - 1):
    if mp.sign(vals[k]) != mp.sign(vals[k + 1]):
        r = mp.findroot(lambda x: mp.re(G(x)), (xs[k], xs[k + 1]), solver='anderson', tol=1e-20)
        real.append(float(r))
print('real-axis zeros in [1/2, %.2f]: %s' % (SG, real))
J = json.load(open('zeros_%s.json' % name)); J['real_axis_zeros'] = real; J['lowbox_Z'] = float(n + P)
json.dump(J, open('zeros_%s.json' % name, 'w'), indent=1)
