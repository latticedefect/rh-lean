# fold_test_v2, wide range: sign of Lam_D(D/4+it) for E8, E8+E8, Leech on t in [0, 40], plus the
# Leech split into Eisenstein and cusp parts at t = 0 (closed form) as a check.
import math, sys, runpy
ns = runpy.run_path('fold2_lib.py')
Lam, lattices = ns['Lam'], ns['lattices']
out = []
for name in ('E8', 'E8+E8', 'Leech', 'Z^1'):
    D, Th = lattices[name]
    ts = [0.05*k for k in range(0, 801)]
    vals = [Lam(D, Th, t) for t in ts]
    ch = [round(ts[k], 2) for k in range(1, len(ts)) if vals[k-1]*vals[k] < 0]
    sc = [v*math.exp(math.pi*t/2)/max(1.0, t)**(D/2-0.5) for v, t in zip(vals, ts)]
    out.append(f'{name:6s} t<40 sign changes: {ch[:12] if ch else "none"}  scaled min/max {min(sc):+.3g}/{max(sc):+.3g}  Lam(40) = {vals[-1]:+.3e}')
z6 = math.pi**6/945; z12 = 691*math.pi**12/638512875
eis = 120*(2*math.pi)**-6*z6*(-1/252)
out.append(f'Leech Lam(6) closed-form Eisenstein part c*{eis:+.4e}; numerical Lam(6) = {Lam(24, lattices["Leech"][1], 0.0):+.6f}; implied Lambda(Delta,6) = {-(Lam(24, lattices["Leech"][1], 0.0)/(65520/691) - eis):+.6e} -> L(Delta,6) = {-(Lam(24, lattices["Leech"][1], 0.0)/(65520/691) - eis)*(2*math.pi)**6/120:.6f} (literature 0.792122...)')
print('\n'.join(out)); open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
