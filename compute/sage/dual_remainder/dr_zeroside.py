# dr_zeroside.py -- zero-side matrices sum 2 Re ghat_k ghat_l(gamma), gamma = -i(rho - 1/2), for a list of zeros of
# Lambda_S given as s = 2 - w from farzeros_<...>.json (all with Im w > 0; conjugates via 2 Re), on both spans.
# Same bases and grid (2^13, trapezoid) as dr_forms.py.  Usage: sage -python dr_zeroside.py p farzeros.json [PREC]
import sys, json, os
from sage.all import RealField, ComplexField
p = int(sys.argv[1]); fz = json.load(open(sys.argv[2])); PREC = int(sys.argv[3]) if len(sys.argv) > 3 else 200
RF = RealField(PREC); CF = ComplexField(PREC)
N = p // 108; L = RF(N).log(); L2 = L / 2; DELTA = min(L / 4, RF(1) / 4); PI = RF.pi()
OM = 2 * PI / L; TC = RF(0.9) * PI / L; SIGS = [L / 4, L / 8, L / 16]; NB = 22
SPANS = {'cosine': list(range(16)), 'thesis': list(range(16, 22))}
def Sx(x):
    if x <= 0: return RF(0)
    if x >= 1: return RF(1)
    a = (-1 / x).exp(); b = (-1 / (1 - x)).exp(); return a / (a + b)
def gvals(w):
    b = Sx((L2 - abs(w)) / DELTA)
    if b == 0: return [RF(0)] * NB
    c1 = (OM * w).cos(); cs = [RF(1), c1]
    for k in range(2, 16): cs.append(2 * c1 * cs[-1] - cs[-2])
    e = (w / 2).exp(); ei = 1 / e
    return [c * b for c in cs] + [(e + ei) / 2 * b, (TC * w).cos() * b, w * (e - ei) / 2 * b] + [(-(w * w) / (2 * s * s)).exp() * b for s in SIGS]
MC = 2 ** 13; dx = L / MC; wc = [-L2 + i * dx for i in range(MC + 1)]
Gc = [gvals(w) for w in wc]
def ghat(gam):
    e = (CF(0, 1) * gam * wc[0]).exp(); st = (CF(0, 1) * gam * dx).exp(); acc = [CF(0)] * NB
    for i in range(MC + 1):
        g = Gc[i]
        if g[0] != 0 or g[16] != 0:
            for k in range(NB): acc[k] += g[k] * e
        e *= st
    return [dx * a for a in acc]
pairs = [(k, l) for sp in SPANS.values() for a, k in enumerate(sp) for l in sp[a:]]
Mx = {kl: RF(0) for kl in pairs}; per = []
for z in fz['zeros']:
    rho = CF(z['s_re'], z['w_im']); gam = -CF(0, 1) * (rho - RF(1) / 2)
    v = ghat(gam)
    for (k, l) in pairs: Mx[(k, l)] += 2 * (v[k] * v[l]).real()
    per.append([z['s_re'], z['w_im'], [[str(x.real()), str(x.imag())] for x in v]])
out = dict(p=p, src=sys.argv[2], n=len(fz['zeros']), mats={"%d,%d" % kl: str(x) for kl, x in Mx.items()}, per=per)
fn = "zeroside_%d_%s" % (p, os.path.basename(sys.argv[2]))
json.dump(out, open(fn, "w")); print("wrote", fn, "zeros", len(fz['zeros']))
