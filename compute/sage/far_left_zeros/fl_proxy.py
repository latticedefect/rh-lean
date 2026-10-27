# fl_proxy.py -- saddle-point proxy for the single-zero weight (to choose which float-unresolved zeros get an mpmath weight):
# log10 w ~ 2 (b L/2 - Re 2 sqrt(-i gamma Delta)) / ln 10, gamma = Im w + i b, b = Re w - 3/2 (edge saddle of the bump e^{-Delta/x}).
import sys, json, math, cmath
N = int(sys.argv[1]); W = json.load(open(sys.argv[2])); L = math.log(N); Dl = min(L / 4, 0.25)
done = {}
try:
    for r in json.load(open(sys.argv[2].replace("weights_", "weights_mp_"))): done[(round(r['w_re'], 6), round(r['w_im'], 4))] = r['log10_weight_mp']
except FileNotFoundError: pass
rows = []
for r in W['zeros']:
    b = r['w_re'] - 1.5; g = complex(r['w_im'], b)
    px = 2 * (b * L / 2 - (2 * cmath.sqrt(-1j * g * Dl)).real) / math.log(10)
    key = (round(r['w_re'], 6), round(r['w_im'], 4))
    rows.append((px, r['reliable'], r['log10_weight'] if r['reliable'] else done.get(key), r['w_re'], r['w_im']))
rows.sort(key=lambda x: -x[0])
for x in rows[:12]: print("proxy %.1f  reliable %s  weight %s  w = %.4f%+.2fi" % (x[0], x[1], "%.2f" % x[2] if x[2] is not None else "-", x[3], x[4]))
