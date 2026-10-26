# max over the span of |ghat(T + i y)|^2 / ||g||^2 (= v^* A0^{-1} v), the weight one zero at gamma = T + i y can put
# on the span (operator norm of its rank-2 term ~ this number).  Usage: sage -python dr_profile.py forms_<p>_<MF>.json
import sys, json
import mpmath as mp
mp.mp.dps = 40
F = json.load(open(sys.argv[1]))
for spn, sp in F['spans'].items():
    n = len(sp); Nm = mp.matrix(n, n)
    for a, k in enumerate(sp):
        for b, l in enumerate(sp):
            kk, ll = min(k, l), max(k, l); Nm[a, b] = mp.mpf(F['mats']['%d,%d' % (kk, ll)]['A0'])
    Ni = mp.inverse(Nm)
    rows = {}
    for T, y, v in F['profile']:
        vv = mp.matrix([mp.mpc(mp.mpf(v[k][0]), mp.mpf(v[k][1])) for k in sp])
        w = (vv.H * Ni * vv)[0].real
        rows.setdefault(y, []).append((T, w))
    print("p=%d span %s: max_V |ghat(T+iy)|^2/||g||^2" % (F['p'], spn))
    Ts = [T for T, _ in rows[0.0]]
    print("   y \\ T " + " ".join("%8d" % T for T in Ts))
    for y in sorted(rows):
        print("   %5.1f  " % y + " ".join("%8.1e" % float(w) for _, w in rows[y]))
    for nm, key in (('far', 'vfar'), ('strip', 'vstrip')):
        for b, g, v in F[key]:
            vv = mp.matrix([mp.mpc(mp.mpf(v[k][0]), mp.mpf(v[k][1])) for k in sp])
            w = (vv.H * Ni * vv)[0].real
            if nm == 'far' or abs(b - 0.5) > 0.3:
                print("   %s zero %.4f%+.3fi: weight %.3e" % (nm, b, g, float(w)))
