# per-zero weight max_V |ghat(gamma)|^2/||g||^2 for the extended far zeros (zeroside_*.json), both spans
import sys, json
import mpmath as mp
mp.mp.dps = 40
F = json.load(open(sys.argv[1])); Z = json.load(open(sys.argv[2]))
for spn, sp in F['spans'].items():
    n = len(sp); Nm = mp.matrix(n, n)
    for a, k in enumerate(sp):
        for b, l in enumerate(sp):
            Nm[a, b] = mp.mpf(F['mats']['%d,%d' % (min(k, l), max(k, l))]['A0'])
    Ni = mp.inverse(Nm); rows = []
    for sre, wim, v in Z['per']:
        vv = mp.matrix([mp.mpc(mp.mpf(v[k][0]), mp.mpf(v[k][1])) for k in sp])
        rows.append((sre, wim, float((vv.H * Ni * vv)[0].real)))
    print("span %s: s = 2 - w, weight" % spn)
    print("  " + "; ".join("%.2f%+.1fi: %.1e" % r for r in sorted(rows, key=lambda r: -r[2])))
