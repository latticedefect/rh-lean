# l5_weil.py -- P1 / P2 Weil side: Q_eta, Q_level (cs) and pieces on spans cos_a, thesis_a, a = L5003/2, /4, /8,
# at level p. Usage: sage -python l5_weil.py p  -> weil_<p>.npz, weil_<p>.json, stdout log
import sys, json, math, time
import numpy as np
from l5core import *
T0 = time.time()
p = int(sys.argv[1])
L5 = math.log(5003 // 108)                      # fixed support across levels (P2): L = log 46
AS = {'L/2': L5 / 2, 'L/4': L5 / 4, 'L/8': L5 / 8}
N = p // 108; N0 = N + 1
ext = "rows_ext_5003_20000.npz" if p == 5003 else None
D = load_D(p, ext)
assert int(np.nonzero(D)[0][0]) == N0
farz = []
if p == 5003:
    FZ = json.load(open(RC + "2026-10-25_dual_remainder/farzeros_5003_all.json"))
    farz = [(z['w_re'], z['w_im']) for z in FZ['zeros']]
Zs = json.load(open(INTAKE + "/forward_zeros/zeros_%d.json" % p))
strip = [(z["re"], z["im"], z["mult"]) for z in Zs["eta"]["zeros"]]
Leta = json.load(open(INTAKE + "/joint_weil/lfun_zeros.json"))["zeros"]["L_eta"]
print("p=%d N=%d N0=%d; D terms to n=%d; far zeros (Re w>5) %d; strip zeros %d (Re %.3f..%.3f, Im <= %.1f); L(eta) zeros %d (<= %.1f)"
      % (p, N, N0, len(D) - 1, len(farz), len(strip), min(z[0] for z in strip), max(z[0] for z in strip), max(z[1] for z in strip), len(Leta), max(Leta)))
out = {}; res = {}
for tag, a in AS.items():
    t1 = time.time()
    sp = Span(a)
    P = dualfree_pieces(sp, p, N0)
    Qeta = P['arch108'] - 2 * P['comb_eta1']
    Rfree = P['Gamma'] + P['cond'] * P['A0'] + P['comb_eta1']   # R_level without comb_D^rem
    entry = dict(a=a)
    for k in ('A0', 'arch108', 'Gamma', 'comb_eta1'): out['%s_%s' % (tag, k)] = P[k]
    out['%s_Qeta' % tag] = Qeta
    # strip-limited (iv): Q_eta + Z_strip(level) - Z_eta, both cut at the same height
    H = max(z[1] for z in strip)
    Zst = zero_form(sp, strip); Zet = zero_form(sp, [(0.5, g, 1) for g in Leta if g <= H])
    out['%s_Zstrip' % tag] = Zst; out['%s_Zeta' % tag] = Zet
    if p == 5003 or True:
        cD, info = combD_cs(sp, p, D, farz, X=6.0, DT=0.02)
        out['%s_combD' % tag] = cD; out['%s_IX' % tag] = info.pop('IX'); out['%s_ZS' % tag] = info.pop('ZS')
        Qlev = P['arch108'] + (math.log(p / 108)) * P['A0'] + P['Gamma'] - P['comb_eta1'] - P['logN0'] * P['A0'] - cD
        out['%s_Qlevel' % tag] = Qlev
        entry['cs_info'] = info
    if farz:
        Zf = zero_form(sp, [(2 - x, y, 1) for (x, y) in farz])
        out['%s_Zfar' % tag] = Zf
    res[tag] = entry
    print("[%6.1fs] a=%s=%.4f done (%.1fs); cs: %s" % (time.time() - T0, tag, a, time.time() - t1, entry.get('cs_info')), flush=True)
np.savez("weil_%d_x6.npz" % p, **out)
json.dump(dict(p=p, N=N, N0=N0, AS=AS, res=res), open("weil_%d_x6.json" % p, "w"), indent=1, default=float)
print("wrote weil_%d_x6.npz; %.1fs" % (p, time.time() - T0))
